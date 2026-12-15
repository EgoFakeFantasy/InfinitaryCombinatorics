import InfinitaryCombinatorics.PCF.GuardedReceiver

/-!
# Choosing address witnesses with the gate on the selected row
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
structure GuardedReadout (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R : Set (Point δ)) (i : Point δ) (q : ℕ → ℕ) (G : ℕ → Set (Point δ))
    (W : Point δ × ℕ → Ideal (Point δ)) : Prop where
  law : ∀ x, CutLaw R i (W x)
  entry : ∀ n, ∀ s ∈ G n, CutLaw (terminalFloor k B R (q n)) i (W (s,n+1)) ∧
    HasTrueCofinality (frame (pairedRow k (fun _ => n)) (W (s,n+1)))
      (length (finStep (k s) (n+1)))

theorem GuardedLabels.readout (h : GuardedLabels k B R i τ q G)
    (hu : CutLaw R i U) : ∃ W, GuardedReadout k B R i q G W := by
  classical
  have aux (n) (s) : ∃ V, CutLaw R i V ∧ (s ∈ G n →
      CutLaw (terminalFloor k B R (q n)) i V ∧ HasTrueCofinality
        (frame (pairedRow k (fun _ => n)) V) (length (finStep (k s) (n+1)))) := by
    by_cases hs : s ∈ G n
    · obtain ⟨V,hv,ht⟩ := (h.labels n s hs).2.2
      exact ⟨V,hv.enlarge (fun _ hj => hj.1),fun _ => ⟨hv,ht⟩⟩
    exact ⟨U,hu,fun hh => (hs hh).elim⟩
  choose V hv ha using aux
  exact ⟨fun x => V x.2.pred x.1,fun _ => hv _ _,fun n s => ha n s⟩

theorem GuardedReadout.join (h : GuardedReadout k B R i q G W)
    (hu : H.IsUltrafilterDual) : CutLaw R i (H.fubini W) := by
  refine ⟨hu.fubini W (fun j => (h.law j).ultra),?_,?_⟩
  · exact (Ideal.fubini_eventually_iff H W _).mpr (H.eventually_of_forall fun j => (h.law j).sites)
  intro t ht
  exact (Ideal.fubini_eventually_iff H W _).mpr
    (H.eventually_of_forall fun j => (h.law j).finalSeg _ ht)

end InfinitaryCombinatorics.PCF
