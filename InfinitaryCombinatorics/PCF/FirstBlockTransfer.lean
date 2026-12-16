import InfinitaryCombinatorics.PCF.FirstBlockCuts

/-!
# Stationary, simultaneous first-block omission on one Fréchet ladder
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}

/-- No anchoring or two-block hypothesis. Both natural thresholds
precede the choice of station, ideal, row, cofinality, and scale. -/
structure SimultaneousFirstBlock (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (S : Set (Point δ)) (i t : Point δ) (a R : ℕ) (e : ℕ → Point δ)
    (c b : ℕ → Cardinal.{u}) : Prop extends FirstGapLadder k μ S i t a e c where
  singular : ∀ m, (k (e m)).IsSingular
  screen : StationRowLadder k S i (fun _ _ => True) (fun m _ => m+1) e b
  late_eq : ∀ n, b (a+n) = c (n+1)
  excluded : ∀ r ≥ R, ∀ n, b n ≠ finStep (k i) (r+1)
  cuts : ∀ K : Ideal (Point δ), K.IsProper → ((Ideal.finiteSet ℕ).pushforward e).Le K →
    ∀ n, ∀ r ≥ R, FirstBlockCuts k i K (a+n) (c (n+1)) (finStep (k i) (r+1))

theorem FirstGapLadder.simultaneous (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hi : Order.cof (Iio i) = ℵ₀)
    (hs : ∀ m, (k (e m)).IsSingular) :
    ∃ R f b, range f ⊆ range e ∧ SimultaneousFirstBlock k μ S i t a R f c b := by
  obtain ⟨f,b,hf,p',hs',w,hb⟩ := p.all_positive h hi hs
  obtain ⟨R,hR⟩ := p'.first_floor hb
  refine ⟨R,f,b,hf,p',hs',w,hb,hR,?_⟩
  intro K hj he n r hr
  rw [← hb]
  have hl : finStep (k i) (r+1) < b (a+n) := by
    rw [hb]
    exact (finStep_lt_omegaStep _ _).trans ((lt_finStep_succ _ _).trans_le (p.late n).1)
  exact w.cuts_of_omitted h hs' hj he (finStep_regular (h.aleph i) r)
    (lt_finStep_succ _ _) hl (fun m _ => hR r hr m)

theorem FiniteRowClub.stationary_first_block (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    ∃ a R, PcfProject.Stationary {i ∈ StrictLimitPoints S | Order.cof (Iio i) = ℵ₀ ∧
      (k i).IsSingular ∧ (k i).ord.cof = ℵ₀ ∧
        ∃ t e c b, horizontalRow k 0 t < μ ∧ SimultaneousFirstBlock k μ S i t a R e c b} := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  obtain ⟨C,_,_,_,_,_,_,H⟩ := hf.receiver_data hm hd hu hk hb hg hc hw IsClub.univ
  have h := H.cutRowData hm hu hk hb hg hc hw
  obtain ⟨a,ha⟩ := hf.stationary_scale_rigidity hm hd hu hk hb hg hc he hw hbad hS
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  let P (i : Point δ) (R : ℕ) := ∃ t e c b, horizontalRow k 0 t < μ ∧
    SimultaneousFirstBlock k μ S i t a R e c b
  have hst : PcfProject.Stationary {i ∈ StrictLimitPoints S | Order.cof (Iio i) = ℵ₀ ∧
      (k i).IsSingular ∧ (k i).ord.cof = ℵ₀ ∧ ∃ R, P i R} := by
    refine PcfProject.stationary_mono ?_ ha
    rintro i ⟨hi,hi',hik,hcf',t,e,c,hl,p,_,hsing,_⟩
    obtain ⟨R,f,b,_,w⟩ := p.simultaneous h hi' hsing
    exact ⟨hi,hi',hik,hcf',R,t,f,c,b,hl,w⟩
  choose! g hg' using fun i (hi : i ∈ {i ∈ StrictLimitPoints S | Order.cof (Iio i) = ℵ₀ ∧
      (k i).IsSingular ∧ (k i).ord.cof = ℵ₀ ∧ ∃ R, P i R}) => hi.2.2.2.2
  obtain ⟨R,T,hT,hs,heq⟩ := exists_stationary_eqOn_const_of_small_codomain hcf hω g hst
  refine ⟨a,R,PcfProject.stationary_mono ?_ hs⟩
  intro l hl
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hT hl
  have hx : P l R := (show g l = R from heq hl) ▸ hg' _ (hT hl)
  exact ⟨h₁,h₂,h₃,h₄,hx⟩

end InfinitaryCombinatorics.PCF
