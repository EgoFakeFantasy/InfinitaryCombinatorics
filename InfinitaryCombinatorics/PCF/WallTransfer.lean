import InfinitaryCombinatorics.PCF.WallAlternative

/-!
# Sh:805, Theorem 2.7: all prescribed laws at one stationary first-gap ladder
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {J K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {f g : Point δ → ℕ}
  {W : Ideal (Point δ × ℕ)}

theorem FiniteRowClub.stationary_wall_transfer (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    ∃ a, PcfProject.Stationary {i ∈ StrictLimitPoints S | Order.cof (Iio i) = ℵ₀ ∧
      (k i).IsSingular ∧ (k i).ord.cof = ℵ₀ ∧
        ∃ t e c, horizontalRow k 0 t < μ ∧ FirstGapLadder k μ S i t a e c ∧
          (∀ m, (k (e m)).IsSingular) ∧
          (GapAnchor k t a c ∨ GapCutOmission k i t a e c) ∧
          (c 0 = horizontalRow k 0 t ∨ GapAnchor k t a c → SlopeBlock k t a c) ∧
          (SlopeBlock k t a c → SlopeAlternative k i t e a (c 0) ∧
            ∀ K : Ideal (Point δ), K.IsProper → ((Ideal.finiteSet ℕ).pushforward e).Le K →
              WallAlternative k i t K (c 0)) ∧
          (∀ K : Ideal (Point δ), K.IsProper → ((Ideal.finiteSet ℕ).pushforward e).Le K →
            ∃ ρ, k i < ρ ∧ RectangleFloor k K ρ (c 0) ∧
              (ρ < horizontalRow k 0 t → FloorDip k K ρ (c 0)))} := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  obtain ⟨C,_,_,_,_,_,_,H⟩ := hf.receiver_data hm hd hu hk hb hg hc hw IsClub.univ
  have h := H.cutRowData hm hu hk hb hg hc hw
  obtain ⟨T,ht,_,hs⟩ := hf.trace_plateau hd hu hk hg hc hw h.system hS
  obtain ⟨a,ha⟩ := hf.stationary_scale_rigidity hm hd hu hk hb hg hc he hw hbad hs.stationary
  refine ⟨a,PcfProject.stationary_mono ?_ ha⟩
  rintro i ⟨hi,hi',hik,hcf,t,e,c,hl,p,_,hsing,hr⟩
  refine ⟨strictLimitPoints_mono ht hi,hi',hik,hcf,t,e,c,hl,
    ⟨p.toStrictBlockLadder.monotone ht,p.later,p.first,p.address,p.lower,p.large⟩,
    hsing,hr,p.block_of_endpoint h hl,fun hbl => ⟨p.slopes h hbl,
      fun K hj hj' => p.walls h hs hj hj' hbl⟩,?_⟩
  intro K hj hj'
  obtain ⟨ρ,hρ,q⟩ := p.rectangle_floor h hs hj hj'
  exact ⟨ρ,hρ,q,q.dip h p hj'⟩

end InfinitaryCombinatorics.PCF
