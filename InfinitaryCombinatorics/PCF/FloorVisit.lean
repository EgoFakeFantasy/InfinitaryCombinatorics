import InfinitaryCombinatorics.PCF.FloorMatrix

/-!
# Upper tests on actual visits; rejection of all candidates below the first block
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ χ τ ν : Cardinal.{u}} {I A : Type u} {K : Ideal I}
  {u₀ : A → Cardinal.{u}} {B : Cardinal.{u} → Set A} {d : ℕ → A}
  {p p' : I → A} {r : I → ℕ} {n m : ℕ}

theorem FloorMatrix.marked (w : FloorMatrix χ u₀ B d)
    (hk : K.IsProper) (hs : ∀ y, #I < u₀ y) : FloorVisit χ u₀ B K r (d ∘ r) := by
  refine ⟨hk,hs,fun ρ hρ => K.eventually_of_forall fun x => ?_,
    K.eventually_of_forall fun x => ?_⟩
  · exact hρ.trans ((lt_finStep_succ _ _).trans_eq (w.mark (r x)).symm)
  refine ⟨(w.system.generates _).fiber w.regular w.prog (w.mark _),fun q hq hh => ?_⟩
  have he := (w.system.generates _).le w.regular hh
  exact (finStep_strictMono χ (Nat.succ_lt_succ hq)).not_ge ((w.mark _).symm.trans_le he)

theorem FloorVisit.reject_low (v : FloorVisit χ u₀ B K r p)
    (w : FloorMatrix χ u₀ B d) (hn : ν < χ) :
    K.Eventually fun x => p x ∉ B ν :=
  K.eventually_mono (v.large _ hn) fun _ h hz =>
    h.not_ge ((w.system.generates _).le w.regular hz)

theorem FloorVisit.enters_terminal (v : FloorVisit χ u₀ B K r p)
    (w : FloorMatrix χ u₀ B d) (hh : HeightDiverges K r) :
    K.Eventually fun x => p x ∈ B (Order.succ (omegaStep χ)) := by
  obtain ⟨ρ,hρ,h⟩ := (w.system.generates _).tail_of_minimal_pp
    (omegaStep_singular w.singular.aleph0_le) w.regular w.prog w.vertical
  obtain ⟨n,hn⟩ := below_omegaStep hρ
  refine K.eventually_mono (K.eventually_and v.pass (hh n)) ?_
  intro x hx
  have hm : d (r x) ∈ B (Order.succ (omegaStep χ)) := by
    apply h
    · rw [w.mark]
      exact hn.trans_le ((finStep_strictMono _).monotone (by omega))
    rw [w.mark]
    exact finStep_lt_omegaStep _ _
  apply w.system.transitive _ _ hm
  rw [w.mark]
  exact hx.1.1

end InfinitaryCombinatorics.PCF
