import Observation.Proofs

/-! Two exact examples. The first is a small independent instance of the
certificate theorem. The second is the three-coordinate factor extracted
from the archived schedule by Observation.exampleFactor. -/
namespace Observation.Examples
open Proofs

inductive Node where
  | origin | beginA | endA | beginB | endB
  deriving DecidableEq

open Node

def jobs : List (Arc Node) := [⟨endA,beginA,0,3⟩, ⟨endB,beginB,0,3⟩]

def edges : List (Arc Node) := [
  ⟨origin,beginA,0,3⟩, ⟨endA,beginB,30,3⟩, ⟨endB,origin,-360,3⟩,
  ⟨beginA,endA,120,0⟩, ⟨endA,beginA,-240,0⟩,
  ⟨beginB,endB,120,0⟩, ⟨endB,beginB,-240,0⟩]

def times (x : Int) : Time Node
  | origin => 0
  | beginA => 0
  | endA => x
  | beginB => x+30
  | endB => 360

theorem balanced : Balanced jobs edges := by
  intro i
  cases i <;> decide

theorem example_optimal (x : Int) (lo : 120 ≤ x) (hi : x ≤ 210) :
    Optimal jobs edges (times x) := by
  apply certified_optimal balanced
  · intro a ha
    simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [slack, times] <;> omega
  · intro a ha hw
    simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [slack, times] at hw ⊢ <;> omega

theorem example_value (x : Int) : flux jobs (times x) = 990 := by
  simp [flux, jobs, times]
  omega

/-- The first two and four middle visits translate rigidly. Only rows
4782 and 4356 change duration, exchanging z seconds at equal weight. -/
def factorUnits (z : Int) := 6*5*(240+60) + 3*(124+z+60) + 3*(209-z+60)

theorem factor_score (z : Int) : factorUnits z = 10359 := by
  unfold factorUnits
  omega

theorem factor_ranges (x y z : Int)
    (lo : 0 ≤ x) (xy : x ≤ y) (xz : x ≤ z) (hy : y ≤ 84) (hz : z ≤ 50) :
    124 ≤ 124+z ∧ 124+z ≤ 174 ∧ 159 ≤ 209-z ∧ 209-z ≤ 209 ∧
    (124+z)+(209-z) = 333 ∧ 0 ≤ y-x ∧ y-x ≤ 84 := by omega

def countSlices : Nat → Nat
  | 0 => 0
  | n+1 => countSlices n + (85-n)*(51-n)

theorem slice_count : countSlices 51 = 90610 := by decide

end Observation.Examples
