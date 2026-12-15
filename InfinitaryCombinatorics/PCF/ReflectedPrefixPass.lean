import InfinitaryCombinatorics.PCF.SecondReceiverPass

/-!
# A recurrent separated tower after the second dominant pass
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν γ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j : Point δ} {C E T R D : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {n d N : ℕ}
  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {F : Set Cardinal.{u}} {Z Y : Set ℕ} {L : Ideal (ULift.{u} ℕ)}
  {K : Ideal (Point δ × ℕ)}
  {A X : Set (Point δ)} {W : Ideal (Point δ)} {a : ULift.{u} ℕ → Cardinal.{u}}
  {x : ℕ → Point δ} {z : ℕ → Set ℕ} {q : ℕ → Cardinal.{u}}
  {Y₀ : ℕ → Set (Point δ)} {a₀ : ℕ → Cardinal.{u}} {d₀ : ℕ}
  {H : ℕ → Point δ → Ideal (Point δ)} {c : ℕ → Point δ → Cardinal.{u}}
  {s₀ : ℕ → Point δ} {κ : Cardinal.{u}} {R₀ : Set (Point δ)}
  {J : Point δ → ℕ → Point δ → Ideal (Point δ)}
  {M : Point δ → ℕ} {Z₀ : Point δ → Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {Q S A₁ D₁ E₁ : Set (Point δ)}
  {A₀ : Set (Point δ × ℕ)}
theorem FiniteRowClub.reflected_tower (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (h : ReceiverData k μ C D G P r f)
    (htest : TestsDefects k μ G C) (hE : E ⊆ D)
    (hR : IsClub R) (hr : R ⊆ E) (hdm : DominantTrace k μ G E R) :
    ∃ Q ⊆ R, IsClub Q ∧ DominantTrace k μ G E Q ∧
      ∃ T V b, RecurrentPrefixTower k μ G E Q T V b := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  have h0 (j) := (hu.trans (hk j)).le
  have hp (j) := (mk_ord_toType δ).trans_lt (hk j)
  obtain ⟨Q,hq,hQ,href⟩ := h.reflect_subclub hd hu hk hg hc hw hR (hr.trans hE)
  have hsharp := hdm.sharp hu hk hc hg hw h.system hr hq hQ href
  have hd' : DominantTrace k μ G E Q := fun i W ν hW => hdm i W ν (hW.enlarge hq)
  have hs := hq.trans hr
  have hQ' := (hs.trans hE).trans h.sub
  obtain ⟨V,b,hb'⟩ := exists_relay_table h0 μ G E Q
  have hst := hf.active_defects hm hd hu hk hb hg hc he hw hbad hQ
    h.system htest hQ' hs hd' hb'
  let S := relaySites k μ G E Q
  have hco : IsCofinal S := by
    intro i
    obtain ⟨j,hj,hle⟩ := stationary_isCofinal hst i
    exact ⟨j,hj.1,hle⟩
  obtain ⟨X,hX,hsp⟩ := hb'.spaced_club hd hu hg he
  let T := StrictLimitPoints S ∩ X
  have hT : IsClub T := (strictLimitPoints_isClub hcf hco).inter hcf hX
  have ha : T ⊆ S := fun _ hi => hb'.limit_mem h0 hp h.system hs hQ' htest hco hi.1
  have ht : T ⊆ Q := fun j hj =>
    strictLimitPoints_subset_of_dirSupClosed hQ.dirSupClosed
      (hb'.active j (ha hj)).cut.strict_limit
  refine ⟨Q,hq,hQ,hd',T,V,b,hb',hT,ht,ha,inter_subset_left,
    fun i hi j hj hlt => hsp j hj.2 i (ha hi) hlt,?_,
    fun j hj => (hb'.active j (ha hj)).top h0 hp h.system hs,
    fun _ hi _ hj hle => hb'.nested h0 hp hs (ha hi) (ha hj) hle,?_,?_,
    fun _ hi _ hS hl => hb'.bounded h0 hp h.system hs (ha hi) hS hl⟩
  · intro j hj
    have hj' := h.limits j (hs.trans hE (ht hj))
    have hw' := hb'.active j (ha hj)
    exact hw'.cut.lower hc hg hj' (hc.singular hg hj' hu (hk j))
      (fun l => rowArray_regular h0 (l,0)) (base_lt_horizontalRow k 0) hw'.value
  · exact stationary_mono (fun _ hj => ⟨hj.2,hj.1.2⟩) (stationary_inter_isClub hcf hst hT)
  intro j hj hn
  have hw' := hb'.active j (ha hj)
  exact (hsharp j _ _ hw'.cut ⟨hw'.below,hn,hw'.value⟩).1

end InfinitaryCombinatorics.PCF
