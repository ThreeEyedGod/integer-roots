{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE BlockArguments #-}
{-# LANGUAGE CPP #-}
{-# LANGUAGE ExtendedLiterals #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE StrictData #-}
{-# LANGUAGE TemplateHaskell #-}
{-# LANGUAGE UnboxedTuples #-}
{-# LANGUAGE ViewPatterns #-}
{-# LANGUAGE LinearTypes #-}


-- {-# LANGUAGE Strict #-}

-- {-# OPTIONS -ddump-simpl -ddump-to-file -ddump-stg #-}

-- addition (also note -mfma flag used to add in suppport for hardware fused ops)
-- note that not using llvm results in fsqrt appearing in ddump=simpl or ddump-asm dumps else not
-- removed -fexpose-all-unfoldings may not necessarily help improve max performance. See https://well-typed.com/blog/2024/04/choreographing-specialization-pt1/
-- {-# OPTIONS_GHC -O2 -threaded -optl-m64  -fllvm -fexcess-precision -mfma -funbox-strict-fields -fspec-constr  -fstrictness -funbox-small-strict-fields -fmax-worker-args=32 -optc-O3 -optc-ffast-math #-}

-- |
-- Module:      Math.NumberTheory.Roots.Squares.Internal
-- Copyright:   (c) 2011 Daniel Fischer, 2016-2020 Andrew Lelechenko
-- Licence:     MIT
-- Maintainer:  Andrew Lelechenko <andrew.lelechenko@gmail.com>
--
-- Internal functions dealing with square roots. End-users should not import this module.
-- {-# OPTIONS -ddump-simpl -ddump-to-file #-}
module Math.NumberTheory.Utils.ArthMtic_
  ( _evenInt64#,
    _oddInt64#,
    upLiftDouble#,
    split,
    split#,
    fromInt64,
    -- double,
    largestNSqLTE##,
    bnToFxGtWord#,
    word64FromRvsrdTuple#,
    word64FromWordRvsrdTuple##,
    quot32,
    bigNatSizeInBase4294967296#,
    bigNatToWordList_,
    isqrtInt',
    isqrtWord,
    quot2,
    bigNatToWordVec_,
    threshWMaxDouble,
    bigNatToUnboxedVector_,
    bigNatMulWord'#,
    bigNatEncodeDouble'#
  )
where

-- \*********** BEGIN NEW IMPORTS
import Data.Bits (finiteBitSize, unsafeShiftL)
import qualified Data.Vector.Unboxed as VU
import GHC.Exts
  ( Double (..),
    Double#,
    Int (..),
    Int#,
    Int64#,
    Word (..),
    Word#,
    Word64#,
    decodeDouble_Int64#,
    eqInt64#,
    inline,
    int2Word#,
    int64ToWord64#,
    intToInt64#,
    isTrue#,
    plusWord#,
    plusWord64#,
    quotInt64#,
    remInt64#,
    timesWord2#,
    timesWord64#,
    uncheckedShiftL#,
    word2Double#,
    word2Int#,
    word32ToWord#,
    wordToWord64#,
    (+#),
    (-#),
    (<#), minusWord#, and#, not#,
  )
import GHC.Float.RealFracMethods (floorDoubleInt)
import GHC.Int (Int64 (I64#))
import GHC.Internal.Bignum.Backend.Native (bignat_encode_double, bignat_sub)
import GHC.Num.BigNat (BigNat#, bigNatAdd, bigNatEncodeDouble#, bigNatAddWord#, bigNatFromWord#, bigNatFromWord2#, bigNatFromWord64#, bigNatIndex, bigNatIndex#, bigNatIsOne, bigNatIsZero, bigNatLog2#, bigNatMulWord#, bigNatShiftR#, bigNatSize#, bigNatSub, bigNatZero#)
import GHC.Word (Word32 (..), Word64 (..))
import Numeric.QuoteQuot (quoteQuot)
import GHC.Internal.Bignum.WordArray
import GHC.Internal.Bignum.Primitives


-- ** For zero-copy view of a BigNat#'s Word# limbs as a Primitive Vector Word.
import Data.Primitive.ByteArray (ByteArray(..))
import qualified Data.Vector.Primitive as VP
-- import qualified Data.Vector.Unboxed as VU
import GHC.Exts (Int(..), Word(..), unsafeCoerce#, touch#)
-- import GHC.Num.BigNat (BigNat#, bigNatSize#)
import GHC.ST (ST(..), runST)

-- // Fixed floor missing specialization leading to not inlining of properFractionDouble
-- floorDoubleInteger only gets you to Integer , not Word. Hence if Floor to Integer and then to Word solves the not-inlining issue.

-- *********** END NEW IMPORTS

-- | HELPER functions

--- BEGIN Core numeric helper functions
--- ***********************************

isqrtInt' :: Int -> Int
isqrtInt' n
  | n < r * r = r - 1
  | otherwise = r
  where
    !r = (truncate :: Double -> Int) . sqrt $ fromIntegral n
{-# INLINE isqrtInt' #-}

isqrtWord :: Word -> Word
isqrtWord x
  | x < (r * r)
      -- Double interprets values near maxBound as 2^64, we don't have that problem for 32 bits
      || finiteBitSize (0 :: Word) == 64 && r == 4294967296 =
      r - 1
  | otherwise = r
  where
    !r = (fromIntegral :: Int -> Word) . (truncate :: Double -> Int) . sqrt $ fromIntegral x
{-# INLINE isqrtWord #-}

-- Equivalent to (`quot` 32).
quot32 :: Word -> Word
quot32 = $$(quoteQuot 32)
{-# INLINE quot32 #-}

-- Equivalent to (`quot` 2).
quot2 :: Word -> Word
quot2 = $$(quoteQuot 2)
{-# INLINE quot2 #-}

bigNatSizeInBase4294967296# :: BigNat# -> Word#
bigNatSizeInBase4294967296# a
  | bigNatIsZero a =
      0##
  | otherwise =
      bigNatLogBaseWord4294967296# a `plusWord#` 1##
{-# INLINE bigNatSizeInBase4294967296# #-}

-- | Logarithm for a 2^32 base
bigNatLogBaseWord4294967296# :: BigNat# -> Word#
bigNatLogBaseWord4294967296# bn# = let !(W# w#) = quot32 (W# (bigNatLog2# bn#)) in w# -- bigNatLog2# bn# `quotWord#` 32##
{-# INLINE bigNatLogBaseWord4294967296# #-}

-- | Convert a BigNat into a list of non-zero Words (most-significant first) w/size supplied
bigNatToWordList_ :: Word# -> BigNat# -> Int# -> [Word]
bigNatToWordList_ = go
  where
    go :: Word# -> BigNat# -> Int# -> [Word]
    go _ _ 0# = []
    go 0## bn_ n = bigNatIndex bn_ (n -# 1#) : go 0## bn_ (n -# 1#)
    go m bn_ n = W# m : go 0## bn_ (n -# 1#)
{-# INLINE bigNatToWordList_ #-}

bigNatToPrimVector :: BigNat# -> VP.Vector Word
bigNatToPrimVector bn# = runST $ ST $ \s0 ->
  let len = I# (bigNatSize# bn#)
      ba = ByteArray (unsafeCoerce# bn#)
      s1 = touch# bn# s0
  in (# s1, VP.Vector 0 len ba #)

bigNatToPrimVector_ :: BigNat# -> Int# -> VP.Vector Word
bigNatToPrimVector_ bn# i# = runST $ ST $ \s0 ->
  let len = I# i#
      ba = ByteArray (unsafeCoerce# bn#)
      s1 = touch# bn# s0
  in (# s1, VP.Vector 0 len ba #)

{-# INLINE bigNatToPrimVector #-}
{-# INLINE bigNatToPrimVector_ #-}
bigNatToUnboxedVector :: BigNat# -> VU.Vector Word
bigNatToUnboxedVector bn# =
  let !(VP.Vector off len ba) = bigNatToPrimVector bn#
  in unsafeCoerce# (VP.Vector off len ba)

{-# INLINE bigNatToUnboxedVector #-}
{-# INLINE bigNatToUnboxedVector_ #-}
bigNatToUnboxedVector_ :: BigNat# -> Int# -> VU.Vector Word
bigNatToUnboxedVector_ bn# i# =
  let !(VP.Vector off len ba) = bigNatToPrimVector_ bn# i#
  in unsafeCoerce# (VP.Vector off len ba)


-- | Convert a BigNat into a list of non-zero Words (most-significant first) w/size supplied
bigNatToWordVec_ :: Word# -> BigNat# -> Int# -> VU.Vector Word
bigNatToWordVec_ ix## bn# i# = VU.unfoldr (go ix## bn# (I# i#)) (I# i#)
  where
    go :: Word# -> BigNat# -> Int -> Int -> Maybe (Word, Int)
    go _ _ _ 0 = Nothing
    go m bn_ sz n@(I# n#) = if n == sz then Just (W# m, n - 1) else Just (bigNatIndex bn_ (n# -# 1#), n - 1)
{-# INLINE bigNatToWordVec_ #-}

-- | Integer from a "reversed" tuple of Word32 digits
-- Base 4.21 shipped with ghc 9.12.1 had a toInteger improvement : https://github.com/haskell/core-libraries-committee/issues/259
intgrFromRvsrdTuple :: (Word32, Word32) -> Integer -> Integer
intgrFromRvsrdTuple (0, 0) 0 = 0
intgrFromRvsrdTuple (0, lMSB) base = toInteger lMSB * base
intgrFromRvsrdTuple (lLSB, 0) _ = toInteger lLSB
intgrFromRvsrdTuple (lLSB, lMSB) base = toInteger lMSB * base + toInteger lLSB

-- | Word64# from a "reversed" tuple of Word32 digits
word64FromRvsrdTuple# :: (Word32, Word32) -> Word64# -> Word64#
word64FromRvsrdTuple# (0, 0) _ = 0#Word64
word64FromRvsrdTuple# (0, W32# lMSB#) base# = wordToWord64# (word32ToWord# lMSB#) `timesWord64#` base#
word64FromRvsrdTuple# (W32# lLSB#, 0) _ = wordToWord64# (word32ToWord# lLSB#)
word64FromRvsrdTuple# (W32# lLSB#, W32# lMSB#) base# = (wordToWord64# (word32ToWord# lMSB#) `timesWord64#` base#) `plusWord64#` wordToWord64# (word32ToWord# lLSB#)

{-# INLINE word64FromWordRvsrdTuple## #-}

-- | Word64# from a "reversed" tuple of Word32 digits
word64FromWordRvsrdTuple## :: (# Word#, Word# #) -> Word64#
word64FromWordRvsrdTuple## (# 0##, 0## #) = 0#Word64
word64FromWordRvsrdTuple## (# 0##, lMSB# #) = wordToWord64# (lMSB# `uncheckedShiftL#` 32#) -- lMSB# `timesWord64#` 4294967296#Word64
word64FromWordRvsrdTuple## (# lLSB#, 0## #) = wordToWord64# lLSB#
word64FromWordRvsrdTuple## (# lLSB#, lMSB# #) = wordToWord64# (lMSB# `uncheckedShiftL#` 32#) `plusWord64#` wordToWord64# lLSB# -- don't recurse else it does not inline

{-# INLINE largestNSqLTE## #-}
largestNSqLTE## :: Word64# -> Word64#
largestNSqLTE## w# = case floorDoubleInt (sqrt (fromIntegral (W64# w#)) :: Double) of (I# iI#) -> wordToWord64# $ int2Word# iI#

_evenInt64#, _oddInt64# :: Int64# -> (# Bool, Int64# #)
_evenInt64# n# = (# isTrue# (remInt64# n# 2#Int64 `eqInt64#` 0#Int64), n# `quotInt64#` 2#Int64 #)
_oddInt64# = _evenInt64#
{-# INLINE _evenInt64# #-}
{-# INLINE _oddInt64# #-}

{-# INLINE fromInt64 #-}
fromInt64 :: Int64 %1 -> Int64# 
fromInt64 (I64# x#) = x#

{-# INLINE upLiftDouble# #-}
upLiftDouble# :: Double# -> Int# -> Double#
upLiftDouble# d# 0# = d#
upLiftDouble# d# ex# = case decodeDouble_Int64# d# of (# !m, !n# #) -> bigNatEncodeDouble'# (bigNatFromWord64# (int64ToWord64# m)) (n# +# ex#) -- intEncodeDouble# (int64ToInt# m) (n# +# ex#)

{-# INLINE split #-}
split :: Double -> (Double, Int64)
split (D# d#) = case split# d# of (# s#, ex# #) -> (D# s#, I64# ex#) -- let !(# s#, ex# #) = split# d# in (D# s#, I64# ex#)

{-# INLINE split# #-}
split# :: Double# -> (# Double#, Int64# #)
split# d# =
  let !(# s64, expInt# #) = decodeDouble_Int64# d#
      !(D# s#) = fromIntegral (I64# s64)
      !ex# = intToInt64# expInt#
   in (# s#, ex# #)

-- | Some Constants
-- {-# SPECIALIZE radixW32 :: Word #-}
-- {-# SPECIALIZE radixW32 :: Natural #-}
-- {-# SPECIALIZE radixW32 :: Integer #-}
-- {-# SPECIALIZE radixW32 :: Word64 #-}
-- {-# SPECIALIZE radixW32 :: Int64 #-}
-- radixW32 :: (Integral a) => a
-- radixW32 = 4294967296 -- 2 ^ finiteBitSize (0 :: Word32)

-- {-# SPECIALIZE secndPlaceW32Radix :: Natural #-}
-- {-# SPECIALIZE secndPlaceW32Radix :: Integer #-}
-- secndPlaceW32Radix :: (Integral a) => a
-- secndPlaceW32Radix = 18446744073709551616 -- radixW32 * radixW32

-- sqrtOf2 :: Double
-- sqrtOf2 = 1.4142135623730950488016887242097

-- maxDouble :: Double
-- maxDouble = 1.7976931348623157e308

-- minDouble :: Double
-- minDouble = 4.9406564584124654e-324 -- Minimum positive normalized value for Double as per IEEE 754

-- maxSafeInteger :: Integer
-- maxSafeInteger :: Integer
-- maxSafeInteger = 9007199254740991 -- 2^53 -1 this is the max integer that can be represented without losing precision

-- This is approximately 1.8 x 10^308 representable as Double but will lose precision
-- maxUnsafeInteger :: Integer
-- maxUnsafeInteger = 179769313486231570814527423731704356798070567525844996598917476803157260780028538760589558632766878171540458953514382464234321326889464182768467546703537516986049910576551282076245490090389328944075868508455133942304583236903222948165808559332123348274797826204144723168738177180919299881250404026184124858368

-- https://stackoverflow.com/questions/1848700/biggest-integer-that-can-be-stored-in-a-double

-- double :: Integer -> Integer
-- double x = x `unsafeShiftL` 1

{-# INLINE bnToFxGtWord# #-}
bnToFxGtWord# :: BigNat# -> Word# -> (# Double#, Int64# #)
bnToFxGtWord# !bn# !lgn# =
  if checkFinite (D# test#)
    then (# test#, 0#Int64 #)
    else case lgn# `minusWord#` 94## of -- //FIXME is shift# calc needed. workd without it.
      !rawSh# ->
        let !shift# = rawSh# `and#` not# 1##
         in case bigNatShiftR# bn# shift# of
              -- l# -> case uncheckedShiftRL# l# 1# `minusWord#` 47## of
              --   h# -> let !shift# = (2## `timesWord#` h#) in case bigNatShiftR# bn# shift# of
              !mbn# -> (# bigNatEncodeDouble'# mbn# 0#, intToInt64# (word2Int# shift#) #)
  where
    !test# = bigNatEncodeDouble'# bn# 0#

checkFinite :: Double -> Bool
checkFinite = not . isInfinite
{-# INLINE checkFinite #-}

-- | Threshold for max Double = 512 for 64 bit Word, 14 for 32 bit Word. This is used to determine if a BigNat can be converted to Double without losing precision.
threshWMaxDouble :: Word
threshWMaxDouble = let wordSize = finiteBitSize (0 :: Word) in let numW = if wordSize == 64 then 8 else 14 in let !(I# x#) = wordSize * numW in W# (int2Word# x#)

-- -----************** INLINED VERSIONS OF A FEW BIGNAT FUNCTONS ---------

-- -- | Add a bigNat and a Word#
-- {-# INLINE bigNatAddWord'# #-}
-- bigNatAddWord'# :: BigNat# -> Word# -> BigNat#
-- bigNatAddWord'# a 0## = a
-- bigNatAddWord'# (bigNatIsZero -> True) b = bigNatFromWord# b
-- bigNatAddWord'# a b = bigNatAddWord# a b

-- -- | Base 2 logarithm
-- {-# INLINE bigNatLog2'# #-}
-- bigNatLog2'# :: BigNat# -> Word#
-- bigNatLog2'# (bigNatIsZero -> True) = 0##
-- bigNatLog2'# a = bigNatLog2# a

-- | Multiply a BigNat by a Word#
{-# INLINE bigNatMulWord'# #-}
bigNatMulWord'# :: BigNat# -> Word# -> BigNat#
bigNatMulWord'# a 0## = bigNatZero# (# #)
bigNatMulWord'# a 1## = a
bigNatMulWord'# (bigNatIsZero -> True) _ = bigNatZero# (# #)
bigNatMulWord'# (bigNatIsOne -> True) w = bigNatFromWord# w
bigNatMulWord'# a@(bigNatSize# -> 1#) w = case timesWord2# (bigNatIndex# a 0#) w of
  (# h, l #) -> bigNatFromWord2# h l
bigNatMulWord'# a w = bigNatMulWord# a w

-- {-# INLINE bigNatAdd' #-}

-- -- | Add two bigNats
-- bigNatAdd' :: BigNat# -> BigNat# -> BigNat#
-- bigNatAdd' (bigNatIsZero -> True) b = b
-- bigNatAdd' a (bigNatIsZero -> True) = a
-- bigNatAdd' a b = bigNatAdd a b 

-- {-# INLINE bigNatShiftR'# #-}

-- -- | Bit shift right
-- bigNatShiftR'# :: BigNat# -> Word# -> BigNat#
-- bigNatShiftR'# a 0## = a
-- bigNatShiftR'# a@(bigNatSize# -> 0#) _ = a
-- bigNatShiftR'# a n = bigNatShiftR# a n

-- {-# INLINE bigNatSub' #-}

-- -- | Subtract two BigNat
-- bigNatSub' :: BigNat# -> BigNat# -> (# (# #) | BigNat# #)
-- bigNatSub' a (bigNatIsZero -> True) = (# | a #)
-- bigNatSub' a b@(\x -> isTrue# (bigNatSize# a <# bigNatSize# x) -> True) = (# (# #) | #)
-- bigNatSub' a b = let x = inline bigNatSubUnsafe' a b in (# | x #) -- can be used since the previous line coves the bad case
-- -- bigNatSub' a b = bigNatSub a b 

-- {-# INLINE bigNatSubUnsafe' #-}
-- -- | Subtract two BigNat (don't check if a >= b)
-- bigNatSubUnsafe' :: BigNat# -> BigNat# -> BigNat#
-- bigNatSubUnsafe' a b
--    | bigNatIsZero b = a
--    | otherwise =
--       let szA = wordArraySize# a
--       in withNewWordArrayTrimmed# szA \mwa s->
--             case inline bignat_sub mwa a b s of
--                (# s', 1# #) -> s'
--                (# s', _  #) -> case raiseUnderflow of
--                                  !_ -> s'
--                                  -- see Note [ghc-bignum exceptions] in
--                                  -- GHC.Num.Primitives

{-# INLINE bigNatEncodeDouble'# #-}

-- | Encode (# BigNat mantissa, Int# exponent #) into a Double#
bigNatEncodeDouble'# :: BigNat# -> Int# -> Double#
bigNatEncodeDouble'# (bigNatIsZero -> True) _ = word2Double# 0## -- FIXME: isn't it NaN on 0# exponent?
bigNatEncodeDouble'# a e = bigNatEncodeDouble# a e

-- {-# INLINE bigNatEncodeDouble# #-}

-- -- | Encode (# BigNat mantissa, Int# exponent #) into a Double#
-- bigNatEncodeDouble# :: BigNat# -> Int# -> Double#
-- bigNatEncodeDouble# =
--   --  | bigNatIsZero a
--   --  = word2Double# 0## -- FIXME: isn't it NaN on 0# exponent?

--   --  | True
--   inline bignat_encode_double
