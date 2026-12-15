import InfinitaryCombinatorics.PCF.DominatingPrefix

/-!
# Eliminate nonpersistent markers on a single club

If the persistent markers are nonstationary, diagonal thinning gives
an ambient club on which every missing value captures the entire
earlier prefix. A nested refinement supplies the strict two-block gap.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d e : ℕ} {D : Set (Point δ)}
  {P : ℕ → Set (Point δ)} {r : ℕ → ℕ}

  {f : ℕ → ℕ} {l : Point δ} {A R : Set (Point δ)}

theorem CutLaw.strict_limit (h : CutLaw E i U) : i ∈ StrictLimitPoints E := by
  have hlt : ∃ j, j < i := by
    by_contra hn
    exact h.ultra.1.not_eventually_of_forall_not (fun j hj => hn ⟨j,hj.2⟩) h.sites
  exact h.accumulates hlt (U.eventually_mono h.sites fun _ hj => hj.1)

def DominantTrace (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (E R : Set (Point δ)) : Prop :=
  ∀ i U τ, CutLaw R i U → TerminalDefect k μ U τ →
    (∀ l ∈ E, l < i → (l,0) ∈ B τ) ∧ PrefixTop k E i τ ∧
      omegaStep (omegaStep (k i)) < τ

theorem FiniteRowClub.dominant_of_nonstationary (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))

    (hD : IsClub D) (hB : JechSystem (rowArray k) B)
    (hn : ¬ PcfProject.Stationary {l ∈ D | PersistentOmission k μ B D l}) :
    ∃ E ⊆ D, IsClub E ∧ ∃ R ⊆ E, IsClub R ∧ DominantTrace k μ B E R := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  obtain ⟨Q,hQD,hQ,hp⟩ := simultaneous_omissions hd hu hD k μ B
  obtain ⟨A,hA,ha⟩ := (not_stationary_iff_exists_club_avoids _).mp hn
  let W := Q ∩ A
  have hW : IsClub W := hQ.inter hcf hA
  obtain ⟨F,hF,S,B',P',r',f',h⟩ := hf.receiver_data hm hd hu hk hb hg hc hw hW
  let Y := S ∩ StrictLimitPoints (P' 0)
  have hy : Y ⊆ W := inter_subset_left.trans (h.sub.trans hF)
  have hY : IsClub Y := h.club.inter hcf (strictLimitPoints_isClub hcf
    (stationary_isCofinal (h.levels.level 0).stationary))
  refine ⟨W,inter_subset_left.trans hQD,hW,Y,hy,hY,?_⟩
  intro i U τ hU ht
  have hi := strictLimitPoints_subset_of_dirSupClosed hY.dirSupClosed hU.strict_limit
  have cover (l) (hl : l ∈ W) (hlt : l < i) : (l,0) ∈ B τ := by
    by_contra ho
    exact ha l hl.2 ⟨hQD hl.1,hp i U τ (hU.enlarge (hy.trans inter_subset_left)) ht l hlt ho⟩
  have top := (hU.enlarge hy).prefix_top (fun j => (hu.trans (hk j)).le)
    (fun j => (mk_ord_toType δ).trans_lt (hk j)) hB ht.value cover
  exact ⟨cover,top,h.top_jump hm hu hk hb hg hc hF hi.1 hi.2
    (hU.enlarge inter_subset_left) ht top⟩


end InfinitaryCombinatorics.PCF
