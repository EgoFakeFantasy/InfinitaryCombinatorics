import InfinitaryCombinatorics.PCF.Sh805.LowCutTransfer

/-!
# Source layers from genuine scale cuts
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

/-- The zeroth row is the diagonal of the selected EUBs, the
positive rows are their individual profiles. -/
def cutProfile (v : ℕ → Point δ → Cardinal.{u}) (H : Point δ → ℕ)
    (m : ℕ) (l : Point δ) : Cardinal.{u} :=
  match m with
  | 0 => v (H l) l
  | r+1 => v r l

structure LowCutLayer (k : Point δ → Cardinal.{u}) (S : Set (Point δ)) (i : Point δ)
    (R : ℕ) (e : ℕ → Point δ) (v : ℕ → Point δ → Cardinal.{u}) (H : Point δ → ℕ) :
    Prop where
  increasing : StrictMono e
  sites : ∀ m, e m ∈ S ∩ Iio i
  finalSeg : ∀ l < i, ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j => l < j
  rows : LowCutRows k i R e v
  sweep : LowCutSweep k i e v H
  origin : ∃ n τ, ∃ s : Point τ → Section (fun j => finStep (k j) (n+1)),
    RowScale ((Ideal.finiteSet ℕ).pushforward e) s ∧
      ∀ r, ∃ z g, Order.cof (Iio z) = finStep (k i) (R+r+1) ∧
      ScaleCut ((Ideal.finiteSet ℕ).pushforward e) s z g ∧ v r = fun j => (g j).cof

theorem SimultaneousFirstBlock.layer (w : SimultaneousFirstBlock k μ S i t a R e c b)
    (h : CutRowData k μ G C) : ∃ v H, LowCutLayer k S i R e v H := by
  obtain ⟨s,p⟩ := row_scale_exists (fun j => finStep_regular (h.aleph j) (a+0))
    (Ideal.finiteSet_isProper.pushforward e) (w.actual (0+1))
  obtain ⟨v,H,hv,hH,ho⟩ := w.low_diagonal h 0 p
  exact ⟨v,H,w.increasing,w.sites,w.finalSeg,hv,hH,a+0,c (0+1),s,p,ho⟩

theorem LowCutLayer.bound {v : ℕ → Point δ → Cardinal.{u}} {H : Point δ → ℕ}
    (p : LowCutLayer k S i R e v H) (m l) :
    (cutProfile v H m l).IsRegular ∧ cutProfile v H m l < k l := by
  cases m with
  | zero => exact ⟨p.rows.regular (H l) _,p.rows.low (H l) _⟩
  | succ r => exact ⟨p.rows.regular r _,p.rows.low r _⟩

theorem LowCutLayer.read {v : ℕ → Point δ → Cardinal.{u}} {H : Point δ → ℕ}
    (p : LowCutLayer k S i R e v H) (m) :
    HasTrueCofinality (frame (cutProfile v H m) ((Ideal.finiteSet ℕ).pushforward e))
      (length (horizontalRow k (aboveSlot R m i) i)) := by
  cases m with
  | zero => exact p.sweep.on_ladder
  | succ r => exact p.rows.actual r

end InfinitaryCombinatorics.PCF

/-!
# A single assembly for all outer height selectors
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

/-- All arrays and the address map are fixed before the laws or
selectors. Each inner ladder is taken in the original stationary set. -/
structure LowCutAssembly (k : Point δ → Cardinal.{u}) (S : Set (Point δ)) (i : Point δ)
    (R : ℕ) (e : ℕ → Point δ) (x : Point δ → ℕ → Point δ)
    (v : Point δ → ℕ → Point δ → Cardinal.{u}) (H : Point δ → Point δ → ℕ)
    (q : Point δ → Point δ) : Prop where
  outer : ∀ m, e m < i
  cofinal : ∀ l < i, ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j => l < j
  layers : ∀ j ∈ range e, LowCutLayer k S j R (x j) (v j) (H j)
  addr : ∀ l, q l ∈ range e
  cells : ∀ j ∈ range e, ((Ideal.finiteSet ℕ).pushforward (x j)).Eventually
    fun l => q l = j ∧ l ∉ range e

theorem FirstGapLadder.assemble {T : Set (Point δ)}
    (p : FirstGapLadder k μ T i t a e c)
    (hs : ∀ j ∈ T, ∃ f y d, LowCutLayer k S j R f y d) :
    ∃ x v H q, LowCutAssembly k S i R e x v H q := by
  classical
  letI : Nonempty (Point δ) := ⟨e 0⟩
  choose! x v H hl using hs
  have hz (m) := hl (e m) (p.sites m).1
  obtain ⟨q,hq,hcell⟩ := low_cut_owner (x := x) p.increasing
    (fun m => (Ideal.finiteSet ℕ).eventually_of_forall fun n => ((hz m).sites n).2)
    (fun m => (hz m).finalSeg)
  refine ⟨x,v,H,q,fun m => (p.sites m).2,p.finalSeg,?_,hq,?_⟩
  · rintro _ ⟨m,rfl⟩
    exact hz m
  rintro _ ⟨m,rfl⟩
  exact hcell m

noncomputable section

end

def cutSubstitute (v : Point δ → ℕ → Point δ → Cardinal.{u})
    (H : Point δ → Point δ → ℕ) (q : Point δ → Point δ)
    (m : Point δ → ℕ) (l : Point δ) : Cardinal.{u} :=
  cutProfile (v (q l)) (H (q l)) (m (q l)) l

end InfinitaryCombinatorics.PCF

/-!
# Readout and support of the same lowered product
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

theorem LowCutAssembly.bound (z : LowCutAssembly k S i R e x v H q)
    (h : Point δ → ℕ) (l) :
    (cutSubstitute v H q h l).IsRegular ∧ cutSubstitute v H q h l < k l :=
  (z.layers (q l) (z.addr l)).bound (h (q l)) l

theorem LowCutAssembly.split (z : LowCutAssembly k S i R e x v H q)
    (hj : K.IsProper) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) :
    SplitLaw K (innerCutLaw x) (range e) q :=
  ⟨hj,he _ ((Ideal.finiteSet ℕ).eventually_of_forall mem_range_self),
   fun _ _ => Ideal.finiteSet_isProper.pushforward _,
   fun j hj => (innerCutLaw x j).eventually_mono (z.cells j hj) fun _ h => h.1⟩

theorem LowCutAssembly.inner (z : LowCutAssembly k S i R e x v H q)
    (h : Point δ → ℕ) (j) (hj : j ∈ range e) :
    HasTrueCofinality (frame (cutSubstitute v H q h) (innerCutLaw x j))
      (length (horizontalRow k (aboveSlot R (h j) j) j)) := by
  have p := z.layers j hj
  have hr (l) := (p.bound (h j) l).1
  have hp : (innerCutLaw x j).IsProper := Ideal.finiteSet_isProper.pushforward _
  have ht := p.read (h j)
  apply tcf_of_eventual_eq hr (fun l => (z.bound h l).1) hp (true_length_regular hr hp ht) _ ht
  exact (innerCutLaw x j).eventually_mono (z.cells j hj) fun l hl =>
    congrArg (fun r => cutProfile (v r) (H r) (h r) l) hl.1.symm

theorem LowCutAssembly.support (z : LowCutAssembly k S i R e x v H q)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) :
    (K.fubini (innerCutLaw x)).Eventually (· ∈ ((S ∩ Iio i) \ range e : Set (Point δ))) ∧
    ∀ l < i, (K.fubini (innerCutLaw x)).Eventually fun j => l < j := by
  have hr : K.Eventually (· ∈ (range e)) :=
    he _ ((Ideal.finiteSet ℕ).eventually_of_forall mem_range_self)
  constructor
  · apply K.eventually_mono hr
    rintro _ ⟨m,rfl⟩
    have p := z.layers (e m) (mem_range_self m)
    have hs : (innerCutLaw x (e m)).Eventually (· ∈ (S ∩ Iio (e m) : Set (Point δ))) :=
      (Ideal.finiteSet ℕ).eventually_of_forall p.sites
    exact (innerCutLaw x (e m)).eventually_mono ((innerCutLaw x (e m)).eventually_and hs
      (z.cells _ (mem_range_self m))) fun _ h =>
        ⟨⟨h.1.1,lt_trans h.1.2 (z.outer m)⟩,h.2.2⟩
  exact fun l hl => K.eventually_mono (K.eventually_and hr (he _ (z.cofinal l hl)))
    fun j h => (z.layers j h.1).finalSeg l h.2

end InfinitaryCombinatorics.PCF

/-!
# True cofinality equivalence for arbitrary original height selectors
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

/-- Includes mixed, not necessarily divergent, selectors and the
terminal. The law is fixed before any of these selectors. -/
theorem LowCutAssembly.transport (z : LowCutAssembly k S i R e x v H q)
    (hk : ∀ j, ℵ₀ ≤ k j) (hj : K.IsProper) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (h : Point δ → ℕ) (τ : Cardinal.{u}) :
    HasTrueCofinality (frame (fun j => horizontalRow k (aboveSlot R (h j) j) j) K) (length τ) ↔
    HasTrueCofinality (frame (cutSubstitute v H q h) (K.fubini (innerCutLaw x))) (length τ) := by
  have w := z.split hj he
  have ha (j) : (horizontalRow k (aboveSlot R (h j) j) j).IsRegular :=
    rowArray_regular hk (j,_)
  have hb (l) := (z.bound h l).1
  obtain ⟨Φ,hΦ⟩ := w.order ha hb (z.inner h)
  exact hΦ.tcf hj w.proper_flat ha hb

theorem LowCutAssembly.actual {T : Set (Point δ)}
    (z : LowCutAssembly k S i R e x v H q) (p : FirstGapLadder k μ T i t a e c)
    (hk : ∀ j, ℵ₀ ≤ k j) (hj : K.IsProper) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) :
    HasTrueCofinality (frame (cutSubstitute v H q (fun _ => 0)) (K.fubini (innerCutLaw x)))
      (length (c 0)) ∧
    ∀ n, HasTrueCofinality
      (frame (cutSubstitute v H q (fun _ => a+n+1)) (K.fubini (innerCutLaw x)))
      (length (c (R+n+1))) := by
  refine ⟨(z.transport hk hj he _ _).mp (p.toStationRowLadder.slot_extension hk hj he 0),?_⟩
  intro n
  apply (z.transport hk hj he _ _).mp
  have ht := p.toStationRowLadder.slot_extension hk hj he (R+n+1)
  simpa only [aboveSlot,show a+(R+n)+1 = R+(a+n)+1 by omega] using ht

end InfinitaryCombinatorics.PCF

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
