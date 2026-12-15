import InfinitaryCombinatorics.PCF.PersistentOmissions

/-!
# Normal thinning for the full family of terminal omissions

A separate club may exclude witnesses at each nonpersistent
marker. Their diagonal intersection suffices: the law at i
contains every final segment below i.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d e : ℕ} {D : Set (Point δ)}
  {P : ℕ → Set (Point δ)} {r : ℕ → ℕ}

  {f : ℕ → ℕ} {l : Point δ} {A R : Set (Point δ)}

theorem simultaneous_omissions (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hD : IsClub D)
    (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) :
    ∃ E ⊆ D, IsClub E ∧ ∀ i U τ, CutLaw E i U → TerminalDefect k μ U τ →
      ∀ l < i, (l,0) ∉ B τ → PersistentOmission k μ B D l := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hc := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  have aux (l : Point δ) : ∃ A : Set (Point δ), IsClub A ∧
      (∀ i > l, ∀ U τ, CutLaw (D ∩ A) i U → TerminalDefect k μ U τ →
        (l,0) ∉ B τ → PersistentOmission k μ B D l) := by
    by_cases hp : PersistentOmission k μ B D l
    · exact ⟨univ,IsClub.univ,fun _ _ _ _ _ _ _ => hp⟩
    unfold PersistentOmission at hp
    obtain ⟨A,hn⟩ := not_forall.mp hp
    obtain ⟨hA,hno⟩ := Classical.not_imp.mp hn
    exact ⟨A,hA,fun i hi U τ hU ht ho => (hno ⟨i,hi,U,τ,hU,ht,ho⟩).elim⟩
  choose Q hQ h using aux
  have hdi := diagonalClubHypothesis_of_small_initial_segments hc
    (smallInitialSegments_ord_toType_of_isRegular hd) Q hQ
  refine ⟨D ∩ DiagonalInter Q,inter_subset_left,hD.inter hc hdi,?_⟩
  intro i U τ hU ht l hl ho
  refine h l i hl U τ ⟨hU.ultra,?_,hU.finalSeg⟩ ht ho
  exact U.eventually_mono (U.eventually_and hU.sites (hU.finalSeg l hl)) fun j hj =>
    ⟨⟨hj.1.1.1,diagonalInter_mem hj.1.1.2 hj.2⟩,hj.1.2⟩


end InfinitaryCombinatorics.PCF
