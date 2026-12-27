import MlKem

open MlKem MlKem.Machine

-- Sign-sensitive values and the half-way rounding boundary.
#guard (Source.barrett_reduce 0x8000).toInt == 522
#guard (Source.barrett_reduce 0x7fff).toInt == -523
#guard (Source.Simd.reduce 1665).toInt == -1664
#guard (Source.Simd.reduce (-1665)).toInt == 1664
#guard (Source.canonical (-1)).toNat == 3328
#guard (mont invScale).toInt == 512
#guard (rustRev 1, rustRev 64, rustRev 127) == (64, 1, 127)

-- X^2 is the first nonconstant value at the even projection.
-- X^255 times X is -1, including the negacyclic sign at the boundary.
private def basis (k : Nat) : Poly := Vector.ofFn fun i => if i.val = k then 1 else 0
private def square := Source.forward (load (basis 2))
#guard (read square 0).toNat == 17
#guard (read square 1).toNat == 0
#guard (read square 2).toNat == 3312
#guard Source.inverse square == load (basis 2)
#guard Source.Simd.inverse (Source.Simd.forward (load (basis 255))) == load (basis 255)
#guard Source.inverse (Source.multiply (Source.forward (load (basis 255)))
  (Source.forward (load (basis 1)))) == load ((basis 0).map fun x => -x)

-- With a single inverse, the empty dot is zero and four wrapped products give -4.
private def wraps := List.replicate 4 (load (basis 255), load (basis 1))
private def minusFour := load ((basis 0).map fun x => -(4*x))
#guard Source.dot [] == load zeroPoly
#guard Source.Simd.dot [] == load zeroPoly
#guard Source.dot wraps == minusFour
#guard Source.Simd.dot wraps == minusFour

-- The first inverse sum can differ by *two* moduli. Both traces use
-- generated arithmetic, and snapshot 2 is taken before the midpoint.
private def maximum := load (Vector.replicate 256 (3328 : F))
#guard (read (Source.inverseTrace maximum)[0] 0).toInt == -2
#guard (read (Source.Simd.inverseTrace maximum)[0] (AVX2.position .l2 0)).toInt == 6656
#guard (read (Source.Simd.inverseTrace maximum)[2] (AVX2.position .l8 0)).toInt == 26624
#guard (read (Source.Simd.inverseMidpoint maximum) 0).toInt == -8
#guard AVX2.position .l8 37 == 2 * 16 + 5
#guard AVX2.position .l8 45 == 3 * 16 + 5
#guard AVX2.position .l2 255 == 255

-- A zeroing permute must keep "no input lane" distinct from lane 0.
private def zeroHigh : Source.Simd.Shuffle := fun a b =>
  (Source.Simd._mm256_permute2x128_si256 0x80 a b, b)
#guard Source.Simd.origin zeroHigh 0 == some 0
#guard Source.Simd.origin zeroHigh 8 == none
#guard Source.Simd.origin Source.Simd.swap_halves 8 == some 16
#guard Source.Simd.origin Source.Simd.split_eighths 2 == some 16
#guard Source.Simd.origin Source.Simd.join_eighths 16 == some 2

-- Local lexical bindings must read the updated a in the second assignment.
open scoped MlKem.Source in
example (a b : I16) :
    rust%{ *a = *a + *b; *b = *a - *b; (*a, *b) } = (a+b, a+b-b) := rfl
