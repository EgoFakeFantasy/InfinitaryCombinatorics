import InfinitaryCombinatorics.PCF.SlabScreens

/-!
# Simultaneous rejection of all lower labels in two blocks

A single higher generator covers all but finitely many first-block
labels. The remaining tests are finite, even though the available
law need not be countably complete.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν θ χ ξ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C X : Set (Point δ)} {K U V : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {g : Point δ → ℕ}

variable {T : Type u} {J : Ideal T} {x : T → Point δ × ℕ}

theorem eventually_lower_finStep {P : T → Cardinal.{u} → Prop}
    (h : ∀ ν < τ, J.Eventually fun j => P j ν) (hτ : τ < omegaStep χ) :
    J.Eventually fun j => ∀ ν, χ < ν → ν < τ → P j ν := by
  obtain ⟨m,hm⟩ := below_omegaStep hτ
  refine J.eventually_mono (eventually_below_finStep (χ := χ) h (m+1)) ?_
  intro j hj ν hl hu
  obtain ⟨r,hr⟩ := mem_finStep_interval hl (hu.trans hm).le
  rw [hr] at hu ⊢
  exact hj r.val r.isLt hu

theorem JechSystem.double_screen (hB : JechSystem (rowArray k) B)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hτ : τ.IsRegular) (hn : Order.succ (omegaStep (k i)) ≠ τ)
    (hm : τ ≤ omegaStep (omegaStep (k i)))
    (he : J.Eventually fun j => x j ∈ B τ)
    (ha : ∀ ν < τ, J.Eventually fun j => x j ∉ B ν) :
    J.Eventually fun j => LabelScreen B (k i) τ (x j) := by
  have hs := omegaStep_singular (hk i)
  rcases lt_or_gt_of_ne hn with hlow|hhigh
  · have hτ' : τ < omegaStep (omegaStep (k i)) :=
      lt_of_le_of_ne hm fun eq => (omegaStep_singular hs.aleph0_le).not_isRegular (eq ▸ hτ)
    obtain ⟨ξ,hξ,ht⟩ := (hB.generates _).tail_of_minimal_pp hs
      (rowArray_regular hk) (rowArray_progressive hk hp) hw
    obtain ⟨m,hm'⟩ := below_omegaStep hξ
    have hlo := Order.lt_succ _ |>.trans hlow
    refine J.eventually_mono (J.eventually_and he (J.eventually_and
      (eventually_lower_finStep (P := fun j ν => x j ∉ B ν) ha hτ')
      (J.eventually_and (ha _ hlo) (J.eventually_and (ha _ hlow)
        (eventually_below_finStep (χ := k i) (P := fun j ν => x j ∉ B ν) ha m))))) ?_
    rintro j ⟨hj,hsecond,hmiddle,hterminal,hfirst⟩
    refine ⟨hj,?_⟩
    intro ν hl hu
    rcases lt_trichotomy (omegaStep (k i)) ν with hg|rfl|hg
    · exact hsecond _ hg hu
    · exact hmiddle
    obtain ⟨n,hn'⟩ := below_omegaStep hg
    obtain ⟨r,hr⟩ := mem_finStep_interval hl hn'.le
    rw [hr] at hu ⊢
    rcases lt_or_ge r.val m with hlt|hle
    · exact hfirst _ hlt hu
    have hmem : (i,r.val+1) ∈ B (Order.succ (omegaStep (k i))) :=
      ht (i,r.val+1) (hm'.trans_le ((finStep_strictMono _).monotone
        (Nat.succ_le_succ hle))) (finStep_lt_omegaStep _ _)
    exact fun hh => hterminal (hB.transitive _ _ hmem hh)
  have hτ' := lt_of_le_of_ne (Order.lt_succ_iff.mp hhigh) fun eq =>
    hs.not_isRegular (eq ▸ hτ)
  exact J.eventually_and he
    (eventually_lower_finStep (P := fun j ν => x j ∉ B ν) ha hτ')

end InfinitaryCombinatorics.PCF
