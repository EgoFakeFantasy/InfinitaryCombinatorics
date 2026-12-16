import InfinitaryCombinatorics.PCF.ClubCommonSource

/-!
# All fixed finite rows on a club-extending law have the true global upper bound
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}
  {s : ℕ → Point δ → Cardinal.{u}}
  {W : ℕ → Point δ → Set (Ideal (Point δ))} {f : ℕ → Cardinal.{u}}

theorem GlobalScoreLaw.upper (v : GlobalScoreLaw k E V f) (h : CutRowData k μ G C)
    (hd : δ.IsRegular) (hm : μ.IsSingular) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (n : ℕ) : f (n+1) ≤ finStep μ (n+1) := by
  let A := horizontalRow k (n+1)
  have hr := (h.reading (n+1)).regular
  have hp := (h.reading (n+1)).prog
  have hl := h.large
  obtain ⟨B,hB⟩ := jech_9_5 hr hp
  let Q := {j | ∃ m ≤ n, j ∈ B (finStep μ (m+1))}
  have hlt : δ < μ := by
    let i := (point_nonempty hd).some
    exact (hl i).trans (h.below i)
  have ha (j) : δ < A j := (hl j).trans (lt_finStep_succ _ _)
  have ht (ξ) (hξ : ξ < μ) : (pointNS hd h.uncountable).Eventually fun i => ξ < A i := by
    obtain ⟨i,hi⟩ := he _ hξ
    apply (pointNS_normal hd h.uncountable).2
    exact ⟨_,isClub_Ici i,fun j hj hn =>
      hn ((hi.trans_le (h.strict.monotone hj)).trans (lt_finStep_succ _ _))⟩
  obtain ⟨D,hD,hq⟩ := finStep_club_cover (n := n+1) (W := Q) hd h.uncountable hlt hm
    h.below h.continuous hr hp id ha (fun i => finStep_lt (h.below i) hm _)
    ht ((pointNS hd h.uncountable).eventually_of_forall fun _ => le_rfl)
    (fun j => ⟨_,hB.generates _,fun _ hj => ⟨j.val,Nat.le_of_lt_succ j.isLt,hj⟩⟩)
  by_contra! hno
  have hu := (hB.readout_iff hr hp hp v.ultra.1 id).mp (v.actual (n+1))
  let P₀ (m : ℕ) (j : Point δ) := m ≤ n → j ∉ B (finStep μ (m+1))
  have hw (m : ℕ) : V.Eventually (P₀ m) := by
    by_cases hm : m ≤ n
    · exact V.eventually_mono (hu.2 _ (((finStep_strictMono μ).monotone
        (Nat.succ_le_succ hm)).trans_lt hno)) fun _ h' _ => h'
    exact V.eventually_of_forall fun _ h' => (hm h').elim
  apply v.ultra.1.not_eventually_of_forall_not _ (V.eventually_and (v.clubs D hD)
    (owner_eventually_below hw n))
  rintro j ⟨h₁,h₂⟩
  obtain ⟨m,hm,hh⟩ := hq j h₁
  exact h₂ m hm hm hh

end InfinitaryCombinatorics.PCF
