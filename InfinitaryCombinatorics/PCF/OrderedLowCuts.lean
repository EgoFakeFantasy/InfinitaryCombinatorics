import InfinitaryCombinatorics.PCF.OrderedCutOrdinals

/-!
# Ordered simultaneous first-block lowering on stationary outer cuts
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
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}
  {y : ℕ → Point δ → Cardinal.{u}} {A : Point δ → ℕ}
  {V' : Ideal (Point δ × ℕ)}
  {Z : Point δ → ℕ → Point δ → Ordinal.{u}}
  {D : Point δ → Cardinal.{u}} {B : Point δ → ℕ → Cardinal.{u}}
  {R' : ℕ} {T : Set (Point δ)}

theorem OrderedCutAssembly.read
    {s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (n+1))}
    {F : Section (fun l => finStep (k l) (n+1))}
    (w : OrderedCutAssembly k S i R e x Z H q s F) (hr : CutRowData k μ G C)
    (hk : K.IsProper) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (hp : P.IsProper) (hl : (K.fubini (innerCutLaw x)).Le (P.pushforward Prod.fst)) :
    HasTrueCofinality (frame (fun p => widthAssigned k R (pairOwner q p)) P) (length τ) ↔
    HasTrueCofinality (frame (fun p => (jointCutOrdinal Z H q p).cof) P) (length τ) := by
  rw [jointCutOrdinal_cof]
  exact w.data.joint_iff hr hk he hp hl

/-- No new hypothesis on the failure of the target. The two stationary
choices are successive applications, not a stationary intersection. -/
theorem FiniteRowClub.stationary_ordered (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    ∃ C G a R d T, CutRowData k μ G C ∧ T ⊆ StrictLimitPoints S ∧
      PcfProject.Stationary T ∧
      PcfProject.Stationary {i ∈ StrictLimitPoints T | Order.cof (Iio i) = ℵ₀ ∧
        (k i).IsSingular ∧ (k i).ord.cof = ℵ₀ ∧
        ∃ t e c x q B, horizontalRow k 0 t < μ ∧ FirstGapLadder k μ T i t d e c ∧
          OrderedCutSpine k μ S i a R e x q B} := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  obtain ⟨C,_,_,_,_,_,_,W⟩ := hf.receiver_data hm hd hu hk hb hg hc hw IsClub.univ
  have h := W.cutRowData hm hu hk hb hg hc hw
  obtain ⟨a,R,hR⟩ := hf.stationary_first_block hm hd hu hk hb hg hc he hw hbad hS
  let T := {j ∈ StrictLimitPoints S |
    ∃ u f g b, SimultaneousFirstBlock k μ S j u a R f g b}
  have ht : PcfProject.Stationary T := by
    refine PcfProject.stationary_mono ?_ hR
    rintro j ⟨hj,_,_,_,u,f,g,b,_,p⟩
    exact ⟨hj,u,f,g,b,p⟩
  obtain ⟨d,hd'⟩ := hf.stationary_scale_rigidity hm hd hu hk hb hg hc he hw hbad ht
  refine ⟨_,_,a,R,d,T,h,fun _ hj => hj.1,ht,PcfProject.stationary_mono ?_ hd'⟩
  rintro i ⟨hi,hi',hik,hcf,t,e,c,hl,p,_⟩
  obtain ⟨x,q,B,z⟩ := p.ordered_spine (a := a) (R := R) (S := S) (fun _ hj => hj.2)
  exact ⟨hi,hi',hik,hcf,t,e,c,x,q,B,hl,p,z⟩

end InfinitaryCombinatorics.PCF
