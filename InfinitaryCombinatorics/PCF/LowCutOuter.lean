import InfinitaryCombinatorics.PCF.LowCutTransport

/-!
# Stationary two-level lowering on actual original coordinates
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
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}

/-- Apply the stationary result twice, not by intersecting stationary
sets. The outer witnesses are still taken from the original source
sequence; the inner support is in S and misses every outer address. -/
theorem FiniteRowClub.stationary_lowering (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    ∃ R a T, T ⊆ StrictLimitPoints S ∧ PcfProject.Stationary T ∧
      PcfProject.Stationary {i ∈ StrictLimitPoints T | Order.cof (Iio i) = ℵ₀ ∧
        (k i).IsSingular ∧ (k i).ord.cof = ℵ₀ ∧
        ∃ t e c x v H q, horizontalRow k 0 t < μ ∧ FirstGapLadder k μ T i t a e c ∧
          LowCutAssembly k S i R e x v H q} := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  obtain ⟨C,_,_,_,_,_,_,W⟩ := hf.receiver_data hm hd hu hk hb hg hc hw IsClub.univ
  have h := W.cutRowData hm hu hk hb hg hc hw
  obtain ⟨_,R,hR⟩ := hf.stationary_first_block hm hd hu hk hb hg hc he hw hbad hS
  let T := {j ∈ StrictLimitPoints S | ∃ f y d, LowCutLayer k S j R f y d}
  have ht : PcfProject.Stationary T := by
    refine PcfProject.stationary_mono ?_ hR
    rintro j ⟨hj,_,_,_,_,f,_,_,_,p⟩
    obtain ⟨y,d,w⟩ := p.layer h
    exact ⟨hj,f,y,d,w⟩
  obtain ⟨a,ha⟩ := hf.stationary_scale_rigidity hm hd hu hk hb hg hc he hw hbad ht
  refine ⟨R,a,T,fun _ hj => hj.1,ht,PcfProject.stationary_mono ?_ ha⟩
  rintro i ⟨hi,hi',hik,hcf,t,e,c,hl,p,_⟩
  obtain ⟨x,v,H,q,z⟩ := p.assemble (R := R) (S := S) (fun _ hj => hj.2)
  exact ⟨hi,hi',hik,hcf,t,e,c,x,v,H,q,hl,p,z⟩

end InfinitaryCombinatorics.PCF
