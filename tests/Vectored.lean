import MlKem.Vectored

namespace VectoredTest
open MlKem.Vectored

/-- A payload ending in the marker byte, immediately before more marker
bytes that lie beyond the final return count. -/
def first : Call := ⟨0, 3, [[0], [4, 91], []]⟩
def last : Call := ⟨3, 3, [[0, 172], [165, 165], [165, 165]]⟩
def eof : Call := ⟨6, 0, [[165], []]⟩

def trace : Trace := {
  payload := [91, 0, 172, 165]
  file := [0, 4, 91, 0, 172, 165]
  writes := [⟨0, 1, [[0, 4], [], [91]]⟩, ⟨1, 2, [[4, 91]]⟩, ⟨3, 3, [[0], [172, 165]]⟩]
  reads := [first, last, eof]
}

theorem delivered : Lossless trace := sound (by decide +kernel)

example (rest : Bytes) : unpack (gather trace.reads ++ rest) = some (trace.payload, rest) :=
  delivered.decoded rest

example : trace.writes.flatMap (fun c => List.range' c.offset c.count) = [0, 1, 2, 3, 4, 5] :=
  delivered.written.positions

example : trace.reads.flatMap (fun c => List.range' c.offset c.count) = [0, 1, 2, 3, 4, 5] :=
  delivered.received.positions

example : gather [first] ++ last.image.take 1 = [0, 4, 91, 0] :=
  delivered.received.cut (c := last) [first] [eof] rfl 1 (by decide)

example : ([165, 165] : Bytes)[0]? = (frame trace.payload)[5]? :=
  delivered.received.cell (c := last) [first] [eof] rfl [[0, 172]] [[165, 165]]
    [165, 165] rfl 0 (by decide)

example : ([165, 165] : Bytes)[1]? = some marker :=
  delivered.received.cell (c := last) [first] [eof] rfl [[0, 172]] [[165, 165]]
    [165, 165] rfl 1 (by decide)

def dirty : Call := { last with buffers := [[0, 172], [165, 165], [165, 7]] }
def clobbered : Trace := { trace with reads := [first, dirty, eof] }

example : gather clobbered.reads = gather trace.reads := by decide +kernel
example : check clobbered = false := by decide +kernel

example : ¬Lossless clobbered := by
  intro h
  have guard := (h.received.steps [first] dirty [eof] rfl).untouched rfl
  exact absurd guard (by decide +kernel)

example : unpack [0, 0, 1, 2] = some ([], [1, 2]) := by decide +kernel
example : unpack [0] = none := by decide +kernel
example : unpack [1, 0, 1] = none := by decide +kernel
example : unpack [0, 1, 1] = some ([1], []) := by decide +kernel
example : unpack [256, 0] = none := by decide +kernel

end VectoredTest
