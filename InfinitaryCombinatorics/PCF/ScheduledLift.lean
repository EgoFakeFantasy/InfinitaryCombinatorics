import InfinitaryCombinatorics.PCF.CoupledRegion

/-!
# One common small lift, including all original rows and every owner tail
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E S T : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {J Y : Type u} {r : Point δ → ℕ} {H : J → Point δ → ℕ}
  {D : Ideal Y} {e : Y → CutFiber P} {ν : J → Cardinal.{u}}

structure ScheduledLift (k : Point δ → Cardinal.{u}) (V : Ideal (Point δ))
    (H : J → Point δ → ℕ) (F B : J → Set (Point δ))
    (e : Y → CutFiber P) (D : Ideal Y) (z : J → Y → Cardinal.{u})
    (s : ℕ → Y → Cardinal.{u}) : Prop where
  small : #Y ≤ δ
  ultra : D.IsUltrafilterDual
  tail : ∀ i, D.Eventually (fun y => e y ∈ fiberRegion P (Ici i))
  marked : ∀ j, D.Eventually (fun y => e y ∈ fiberRegion P (F j) ∧ (e y).law.Eventually (B j))
  scheduled : ∀ j, CoupledRead k V D e (H j) (z j)
  fixed : ∀ m, CoupledRead k V D e (fun _ => m) (s m)

theorem CutRowData.row_codes (h : CutRowData k μ G C) :
    ∃ c : ℕ → Point δ, ∃ g : Point δ → ℕ, ∀ n, g (c n) = n := by
  have hh : #(ULift.{u} ℕ) ≤ #(Point δ) := by
    simp only [mk_uLift,mk_nat,lift_aleph0,Point,mk_ord_toType]
    exact h.uncountable.le
  obtain ⟨f⟩ := (show Nonempty (ULift.{u} ℕ ↪ Point δ) from hh)
  let c (n : ℕ) := f (ULift.up n)
  have hi : Function.Injective c := fun _ _ h' => congrArg ULift.down (f.injective h')
  exact ⟨c,Function.invFun c,Function.leftInverse_invFun hi⟩

end InfinitaryCombinatorics.PCF
