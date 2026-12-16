import InfinitaryCombinatorics.PCF.Sh805.JointCutReaders

/-!
# Ordering prescribed scale cuts beyond a given index
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

open OrdinalProduct
variable {I : Type u} {J : Ideal I} {A : I → Cardinal.{u}} {τ : Cardinal.{u}}
  {s : Point τ → Section A} {g : ℕ → I → Ordinal.{u}} {z : ℕ → Point τ}

/-- We select in order, not by intersecting stationary sets. -/
theorem stationary_cut_list (ht : τ.IsRegular) {T : ℕ → Set (Point τ)}
    (hs : ∀ r, PcfProject.Stationary (T r)) (x : Point τ) :
    ∃ z, StrictMono z ∧ (∀ r, x < z r) ∧ ∀ r, z r ∈ T r := by
  letI := Cardinal.noMaxOrder ht.aleph0_le
  have step (r : ℕ) (y : Point τ) : ∃ z ∈ T r, y < z := by
    obtain ⟨w,hw⟩ := exists_gt y
    obtain ⟨z,hz,hzw⟩ := stationary_meets_club (hs r) (PcfProject.isClub_Ici w)
    exact ⟨z,hz,hw.trans_le hzw⟩
  choose f hf hlt using step
  let z : ℕ → Point τ := Nat.rec (f 0 x) (fun n y => f (n+1) y)
  have hi : StrictMono z := strictMono_nat_of_lt_succ fun n => hlt (n+1) (z n)
  refine ⟨z,hi,fun r => (hlt 0 x).trans_le (hi.monotone (Nat.zero_le r)),?_⟩
  rintro (_|r)
  · exact hf 0 x
  exact hf (r+1) (z r)

noncomputable section

end

end InfinitaryCombinatorics.PCF

/-!
# A common ordered interval for the selected exact bounds
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

open OrdinalProduct
variable {I : Type u} {J : Ideal I} {A : I → Cardinal.{u}} {τ : Cardinal.{u}}
  {s : Point τ → Section A} {g : ℕ → I → Ordinal.{u}} {z : ℕ → Point τ}

/-- These are bounds for the cuts themselves, not only for their
cofinalities. The upper endpoint is a genuine term of the same scale. -/
theorem RowScale.cut_steps (p : RowScale J s) (F : Section A) {x : Point τ}
    (hx : J.Eventually fun i => F i < s x i) (hi : StrictMono z)
    (hz : ∀ r, x < z r) (hc : ∀ r, ScaleCut J s (z r) (g r)) (r : ℕ) :
    J.Eventually fun l => sectionOrd F l < g r l ∧
      g r l ≤ ordinalRows s (z r) l ∧ g r l < g (r+1) l := by
  letI : Nonempty (Iio (z r)) := ⟨⟨x,hz r⟩⟩
  have hl := (hc r).1 ⟨x,hz r⟩
  have hu := (ExactUpper.least (hc r)).2 (ordinalRows s (z r))
    fun y => p.ord_inc y.property
  have hh := (hc (r+1)).1 ⟨z r,hi (Nat.lt_succ_self r)⟩
  apply J.eventually_mono (J.eventually_and (J.eventually_and hx hl)
    (J.eventually_and hu hh))
  rintro l ⟨⟨hF,hg⟩,hs,ht⟩
  have h : sectionOrd F l < ordinalRows s x l :=
    Ordinal.ToType.mk.symm.strictMono hF
  exact ⟨h.trans hg,hs,hs.trans_lt ht⟩

end InfinitaryCombinatorics.PCF

/-!
# First-block witnesses with strictly increasing cuts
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

open OrdinalProduct

/-- The actual scale is supplied by the caller. The baseline may
depend on all of its terms. -/
theorem SimultaneousFirstBlock.ordered_slots
    (w : SimultaneousFirstBlock k μ S i t a R e c b)
    (h : CutRowData k μ G C) (n : ℕ)
    {s : Point (c (n+1)) → Section (fun j => finStep (k j) (a+n+1))}
    (p : RowScale ((Ideal.finiteSet ℕ).pushforward e) s)
    (F : Section (fun j => finStep (k j) (a+n+1))) :
    ∃ (z : ℕ → Point (c (n+1))) (d : ℕ → Point δ → Ordinal.{u}),
      StrictMono z ∧ LowCutRows k i R e (fun r l => (d r l).cof) ∧
      (∀ r, Order.cof (Iio (z r)) = finStep (k i) (R+r+1) ∧
        ScaleCut ((Ideal.finiteSet ℕ).pushforward e) s (z r) (d r)) ∧
      ∀ r, ((Ideal.finiteSet ℕ).pushforward e).Eventually fun l =>
        sectionOrd F l < d r l ∧ d r l ≤ ordinalRows s (z r) l ∧ d r l < d (r+1) l := by
  classical
  have hp (r : ℕ) := (w.cuts _ (Ideal.finiteSet_isProper.pushforward e)
    (fun _ h => h) n (R+r) (Nat.le_add_right _ _)).profiles s p
  have ht := true_length_regular (fun j => finStep_regular (h.aleph j) (a+n))
    (Ideal.finiteSet_isProper.pushforward e) (w.actual (n+1))
  obtain ⟨x,hx⟩ := p.cofinal F
  obtain ⟨z,hinc,hxz,hz⟩ := stationary_cut_list ht hp x
  choose d hd using fun r => (hz r).2
  exact ⟨z,d,hinc,⟨fun r j => ((hd r).2.1 j).1,fun r j => ((hd r).2.1 j).2,
    fun r => (hd r).2.2.1,fun r => (hd r).2.2.2⟩,fun r => ⟨(hz r).1,(hd r).1⟩,
    p.cut_steps F hx hinc hxz (fun r => (hd r).1)⟩

end InfinitaryCombinatorics.PCF

/-!
# A single diverging cap for the cuts and their cofinalities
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

theorem LowCutSweep.shrink (p : LowCutSweep k i e y A)
    {M : Point δ → ℕ} (hm : HeightDiverges ((Ideal.finiteSet ℕ).pushforward e) M) :
    LowCutSweep k i e y (fun j => min (A j) (M j)) := by
  refine ⟨fun r => ((Ideal.finiteSet ℕ).pushforward e).eventually_mono
    (((Ideal.finiteSet ℕ).pushforward e).eventually_and (p.1 r) (hm r))
    (fun _ h => lt_min h.1 h.2),?_⟩
  intro K hk he g hg hl
  exact p.2 K hk he g hg (K.eventually_mono hl fun _ h => h.trans (min_le_left _ _))

theorem SimultaneousFirstBlock.screened_rows
    (w : SimultaneousFirstBlock k μ S i t a R e c b)
    (h : CutRowData k μ G C) (p : LowCutRows k i R e y)
    {P : ℕ → Point δ → Prop}
    (hp : ∀ r, ((Ideal.finiteSet ℕ).pushforward e).Eventually (P r)) :
    ∃ H, LowCutSweep k i e y H ∧
      ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j => ∀ r ≤ H j, P r j := by
  obtain ⟨M,hm,hM⟩ := ladder_screen_ceiling w.increasing.injective hp
  obtain ⟨V,hV,_⟩ := w.screen.read (n := 0) (m := 1) (fun _ => rfl)
  have hlim := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ S) hV.strict_limit)
  have hsing := h.continuous.singular h.strict hlim h.uncountable (h.large i)
  have hc (ρ) (hρ : ρ < k i) : ∃ m, ∀ l ≥ m, ρ < k (e l) := by
    obtain ⟨j,hj,hj'⟩ := h.continuous i hlim _ hρ
    obtain ⟨m,hm⟩ := ladder_test_tail (w.finalSeg j hj)
    exact ⟨m,fun _ hl => hj'.trans (h.strict (hm _ hl))⟩
  obtain ⟨H,hH⟩ := p.sweep h.uncountable (h.large i) hsing h.strict w.increasing
    (fun m => (w.sites m).2) hc (h.vertical i)
  exact ⟨_,hH.shrink hm,((Ideal.finiteSet ℕ).pushforward e).eventually_mono hM
    fun _ h r hr => h r (hr.trans (min_le_right _ _))⟩

end InfinitaryCombinatorics.PCF

/-!
# Ordered inner ladders in a prescribed original product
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

open OrdinalProduct

/-- The countably many cuts are on one and the same scale of an
original fixed row. Their ordering certificate is simultaneous below
the stated cap, not an intersection of countably many cofinite sets. -/
structure OrderedCutLayer (k : Point δ → Cardinal.{u}) (S : Set (Point δ)) (i : Point δ)
    (R : ℕ) (e : ℕ → Point δ) (d : ℕ → Point δ → Ordinal.{u}) (H : Point δ → ℕ)
    {τ : Cardinal.{u}} {n : ℕ} (s : Point τ → Section (fun j => finStep (k j) (n+1)))
    (F : Section (fun j => finStep (k j) (n+1))) : Prop where
  data : LowCutLayer k S i R e (fun r l => (d r l).cof) H
  original : RowScale ((Ideal.finiteSet ℕ).pushforward e) s
  bounds : ∃ z : ℕ → Point τ, StrictMono z ∧
    (∀ r, Order.cof (Iio (z r)) = finStep (k i) (R+r+1) ∧
      ScaleCut ((Ideal.finiteSet ℕ).pushforward e) s (z r) (d r)) ∧
    ((Ideal.finiteSet ℕ).pushforward e).Eventually fun l => ∀ r ≤ H l,
      sectionOrd F l < d r l ∧ d r l ≤ ordinalRows s (z r) l ∧ d r l < d (r+1) l

theorem SimultaneousFirstBlock.ordered_layer
    (w : SimultaneousFirstBlock k μ S i t a R e c b)
    (h : CutRowData k μ G C) (n : ℕ)
    {s : Point (c (n+1)) → Section (fun j => finStep (k j) (a+n+1))}
    (p : RowScale ((Ideal.finiteSet ℕ).pushforward e) s)
    (F : Section (fun j => finStep (k j) (a+n+1))) :
    ∃ d H, OrderedCutLayer k S i R e d H s F := by
  obtain ⟨z,d,hz,hr,hc,hs⟩ := w.ordered_slots h n p F
  obtain ⟨H,hH,hpass⟩ := w.screened_rows h hr hs
  exact ⟨d,H,⟨w.increasing,w.sites,w.finalSeg,hr,hH,a+n,c (n+1),s,p,
    fun r => ⟨z r,d r,(hc r).1,(hc r).2,rfl⟩⟩,p,z,hz,hc,hpass⟩

end InfinitaryCombinatorics.PCF

/-!
# Fixing the stationary skeleton before scale and baseline selection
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

/-- The owner map, inner ladders and their entire row-length schedules
are fixed before choosing any late row, scale or lower bound. -/
structure OrderedCutSpine (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (S : Set (Point δ)) (i : Point δ) (a R : ℕ) (e : ℕ → Point δ)
    (x : Point δ → ℕ → Point δ) (q : Point δ → Point δ)
    (B : Point δ → ℕ → Cardinal.{u}) : Prop where
  outer : ∀ m, e m < i
  cofinal : ∀ l < i, ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j => l < j
  layers : ∀ j ∈ range e, ∃ t b, SimultaneousFirstBlock k μ S j t a R (x j) (B j) b
  addr : ∀ l, q l ∈ range e
  cells : ∀ j ∈ range e, (innerCutLaw x j).Eventually fun l => q l = j ∧ l ∉ range e

theorem FirstGapLadder.ordered_spine
    (p : FirstGapLadder k μ T i t d e c)
    (hs : ∀ j ∈ T, ∃ u f g b, SimultaneousFirstBlock k μ S j u a R f g b) :
    ∃ x q B, OrderedCutSpine k μ S i a R e x q B := by
  classical
  letI : Nonempty (Point δ) := ⟨e 0⟩
  choose! u x B b hw using hs
  have hz (m) := hw (e m) (p.sites m).1
  obtain ⟨q,hq,hcell⟩ := low_cut_owner (x := x) p.increasing
    (fun m => (Ideal.finiteSet ℕ).eventually_of_forall fun n => ((hz m).sites n).2)
    (fun m => (hz m).finalSeg)
  refine ⟨x,q,B,fun m => (p.sites m).2,p.finalSeg,?_,hq,?_⟩
  · rintro _ ⟨m,rfl⟩
    exact ⟨_,_,hz m⟩
  rintro _ ⟨m,rfl⟩
  exact hcell m

theorem OrderedCutSpine.scales (w : OrderedCutSpine k μ S i a R e x q B)
    (h : CutRowData k μ G C) (n : ℕ) :
    ∃ s : ∀ j, Point (B j (n+1)) → Section (fun l => finStep (k l) (a+n+1)),
      ∀ j ∈ range e, RowScale (innerCutLaw x j) (s j) := by
  have hrow (j) (hj : j ∈ range e) :
      ∃ s : Point (B j (n+1)) → Section (fun l => finStep (k l) (a+n+1)),
        RowScale (innerCutLaw x j) s := by
    obtain ⟨t,b,p⟩ := w.layers j hj
    exact row_scale_exists (fun l => finStep_regular (h.aleph l) (a+n))
      (Ideal.finiteSet_isProper.pushforward (x j)) (p.actual (n+1))
  haveI (j : Point δ) : Nonempty (Point (finStep (k j) (a+n+1))) :=
    point_nonempty (finStep_regular (h.aleph j) (a+n))
  choose! s hs using hrow
  exact ⟨s,hs⟩

end InfinitaryCombinatorics.PCF

/-!
# All mixed-cut data above an arbitrary original section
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

structure OrderedCutAssembly (k : Point δ → Cardinal.{u}) (S : Set (Point δ))
    (i : Point δ) (R : ℕ) (e : ℕ → Point δ) (x : Point δ → ℕ → Point δ)
    (Z : Point δ → ℕ → Point δ → Ordinal.{u}) (H : Point δ → Point δ → ℕ)
    (q : Point δ → Point δ) {D : Point δ → Cardinal.{u}} {n : ℕ}
    (s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (n+1)))
    (F : Section (fun l => finStep (k l) (n+1))) : Prop where
  data : LowCutAssembly k S i R e x (fun j r l => (Z j r l).cof) H q
  ordered : ∀ j ∈ range e, OrderedCutLayer k S j R (x j) (Z j) (H j) (s j) F

theorem OrderedCutSpine.arrange (w : OrderedCutSpine k μ S i a R e x q B)
    (h : CutRowData k μ G C) (n : ℕ)
    {s : ∀ j, Point (B j (n+1)) → Section (fun l => finStep (k l) (a+n+1))}
    (hs : ∀ j ∈ range e, RowScale (innerCutLaw x j) (s j))
    (F : Section (fun l => finStep (k l) (a+n+1))) :
    ∃ Z H, OrderedCutAssembly k S i R e x Z H q (D := fun j => B j (n+1)) s F := by
  have hl (j) (hj : j ∈ range e) :
      ∃ d H, OrderedCutLayer k S j R (x j) d H (s j) F := by
    obtain ⟨t,b,p⟩ := w.layers j hj
    exact p.ordered_layer h n (hs j hj) F
  choose! Z H hd using hl
  exact ⟨Z,H,⟨w.outer,w.cofinal,fun j hj => (hd j hj).data,w.addr,w.cells⟩,hd⟩

end InfinitaryCombinatorics.PCF

/-!
# Actual ordinal endpoints for joint laws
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

open OrdinalProduct

/-- Zero reads the top of the finite band. A positive slot reads its
own cut when available, otherwise the last cut in the same band. -/
def jointCutOrdinal (Z : Point δ → ℕ → Point δ → Ordinal.{u})
    (H : Point δ → Point δ → ℕ) (q : Point δ → Point δ) (p : Point δ × ℕ) : Ordinal.{u} :=
  match p.2 with
  | 0 => Z (q p.1) (H (q p.1) p.1) p.1
  | r+1 => Z (q p.1) (min r (H (q p.1) p.1)) p.1

theorem jointCutOrdinal_cof (Z : Point δ → ℕ → Point δ → Ordinal.{u})
    (H : Point δ → Point δ → ℕ) (q : Point δ → Point δ) :
    (fun p => (jointCutOrdinal Z H q p).cof) =
      jointLow (fun j r l => (Z j r l).cof) H q := by
  funext p
  rcases p with ⟨l,_|r⟩
  · simp only [jointCutOrdinal,jointLow,cutProfile,clipCut,min_self]
  rfl

variable {s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (n+1))}
  {F : Section (fun l => finStep (k l) (n+1))}

theorem OrderedCutAssembly.band
    (w : OrderedCutAssembly k S i R e x Z H q s F)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) :
    (K.fubini (innerCutLaw x)).Eventually fun l => ∀ r : ℕ,
      sectionOrd F l < jointCutOrdinal Z H q (l,r) ∧
      jointCutOrdinal Z H q (l,r) < (finStep (k l) (n+1)).ord := by
  have hE : K.Eventually fun j => j ∈ range e :=
    he _ ((Ideal.finiteSet ℕ).eventually_of_forall mem_range_self)
  apply K.eventually_mono hE
  intro j hj
  obtain ⟨z,_,_,hz⟩ := (w.ordered j hj).bounds
  apply (innerCutLaw x j).eventually_mono
    ((innerCutLaw x j).eventually_and (w.data.cells j hj) hz)
  rintro l ⟨⟨hq,_⟩,hl⟩
  have bb (r) (hr : r ≤ H j l) : sectionOrd F l < Z j r l ∧
      Z j r l < (finStep (k l) (n+1)).ord :=
    ⟨(hl r hr).1,(hl r hr).2.1.trans_lt (Ordinal.ToType.mk.symm (s j (z r) l)).property⟩
  rintro (_|r)
  · simpa only [jointCutOrdinal,hq] using bb _ le_rfl
  simpa only [jointCutOrdinal,hq] using bb _ (min_le_right r (H j l))

end InfinitaryCombinatorics.PCF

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
