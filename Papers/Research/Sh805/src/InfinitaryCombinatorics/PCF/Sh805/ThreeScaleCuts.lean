import InfinitaryCombinatorics.PCF.Sh805.OrderedLowCuts

/-!
# Composing genuine cuts on the actual scales
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

open OrdinalProduct
variable {I X : Type u} {J : Ideal I} {D : I → Ideal X} {E : Set I} {π : X → I}
  {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {s : ∀ i, Point (a i) → Section b} {τ ν χ : Cardinal.{u}}
  {f : Point τ → Section a} {α : Point τ} {z : Section a} {g : X → Ordinal.{u}}

/-- A prescribed outer cut together with genuine inner cuts at
its coordinate values suffices, without replacing any scale. -/
theorem SplitScales.assemble_exact (w : SplitScales J D E π s)
    (ho : ScaleCut J f α (sectionOrd z))
    (hi : J.Eventually fun i => ScaleCut (D i) (s i) (z i) g) :
    ScaleCut (J.fubini D) (flattenScale π s f) α g := by
  classical
  constructor
  · intro y
    apply (w.cell_iff fun i x => ordinalRows (s i) (f y.val i) x < g x).mpr
    exact J.eventually_mono (J.eventually_and hi (ho.1 y)) fun i h =>
      h.1.1 ⟨f y.val i,Ordinal.ToType.mk.symm.lt_iff_lt.mp h.2⟩
  intro u hu
  have step (i) : ∃ y : Point (a i),
      ScaleCut (D i) (s i) (z i) g → LtMod (D i) u g →
        y < z i ∧ LtMod (D i) u (ordinalRows (s i) y) := by
    by_cases h : ScaleCut (D i) (s i) (z i) g ∧ LtMod (D i) u g
    · obtain ⟨y,hy⟩ := h.1.2 u h.2
      exact ⟨y.val,fun _ _ => ⟨y.property,hy⟩⟩
    exact ⟨z i,fun h₁ h₂ => (h ⟨h₁,h₂⟩).elim⟩
  choose y hy using step
  have he : J.Eventually fun i => y i < z i ∧ LtMod (D i) u (ordinalRows (s i) (y i)) :=
    J.eventually_mono (J.eventually_and hi
      (show J.Eventually (fun i => LtMod (D i) u g) from hu))
      fun i h => hy i h.1 h.2
  have hl : LtMod J (sectionOrd y) (sectionOrd z) :=
    J.eventually_mono he fun _ h => Ordinal.ToType.mk.symm.strictMono h.1
  obtain ⟨v,hv⟩ := ho.2 _ hl
  have hf : LtMod (J.fubini D) u (sectionOrd (flattenTerm π s y)) :=
    (w.cell_iff fun i x => u x < ordinalRows (s i) (y i) x).mpr
      (J.eventually_mono he fun _ h => h.2)
  exact ⟨v,hf.trans ((w.compare y (f v.val)).mpr hv)⟩

end InfinitaryCombinatorics.PCF

/-!
# Exact landing equivalence and uniqueness at the original outer cut
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

open OrdinalProduct
variable {I X : Type u} {J : Ideal I} {D : I → Ideal X} {E : Set I} {π : X → I}
  {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {s : ∀ i, Point (a i) → Section b} {τ ν χ : Cardinal.{u}}
  {f : Point τ → Section a} {α : Point τ} {z : Section a} {g : X → Ordinal.{u}}

theorem SplitScales.cut_iff [Nonempty (Iio α)]
    (w : SplitScales J D E π s) (p : RowScale J f) :
    ScaleCut (J.fubini D) (flattenScale π s f) α g ↔
    ∃ z : Section a, ScaleCut J f α (sectionOrd z) ∧
      J.Eventually fun i => ScaleCut (D i) (s i) (z i) g := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := w.boundary p h
    exact ⟨z,w.outer h hz,w.inner_exact h hz⟩
  rintro ⟨z,ho,hi⟩
  exact w.assemble_exact ho hi

/-- If the outer exact cut was already specified, the recovered
inner cuts occur at precisely its coordinate indices modulo J. -/
theorem SplitScales.prescribed [Nonempty (Iio α)]
    (w : SplitScales J D E π s) (p : RowScale J f)
    (ho : ScaleCut J f α (sectionOrd z)) :
    ScaleCut (J.fubini D) (flattenScale π s f) α g ↔
      J.Eventually fun i => ScaleCut (D i) (s i) (z i) g := by
  refine ⟨fun h => ?_,w.assemble_exact ho⟩
  obtain ⟨y,hy,hc⟩ := (w.cut_iff p).mp h
  apply J.eventually_mono (J.eventually_and (ExactUpper.unique hy ho) hc)
  rintro i ⟨hi,ht⟩
  have he : y i = z i := Ordinal.ToType.mk.symm.injective (Subtype.ext hi)
  exact he ▸ ht

end InfinitaryCombinatorics.PCF

/-!
# Original supports and tails of the split law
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
  {s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (a+n+1))}
  {Y : Point τ → Section D}
  {F : Point τ → Section (fun l => finStep (k l) (a+n+1))}

theorem OrderedCutSpine.split (w : OrderedCutSpine k μ S i a R e x q B)
    (hk : K.IsProper) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) :
    SplitLaw K (innerCutLaw x) (range e) q :=
  ⟨hk,he _ ((Ideal.finiteSet ℕ).eventually_of_forall mem_range_self),
   fun _ _ => Ideal.finiteSet_isProper.pushforward _,
   fun j hj => (innerCutLaw x j).eventually_mono (w.cells j hj) fun _ h => h.1⟩

theorem OrderedCutSpine.flat_sites (w : OrderedCutSpine k μ S i a R e x q B)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) :
    (K.fubini (innerCutLaw x)).Eventually (· ∈ (S ∩ Iio i : Set (Point δ))) := by
  apply K.eventually_mono (show K.Eventually (· ∈ (range e : Set (Point δ))) from
    he _ ((Ideal.finiteSet ℕ).eventually_of_forall mem_range_self))
  rintro _ ⟨m,rfl⟩
  obtain ⟨t,b,p⟩ := w.layers (e m) (mem_range_self _)
  exact (Ideal.finiteSet ℕ).eventually_of_forall fun r =>
    ⟨(p.sites r).1,lt_trans (p.sites r).2 (w.outer m)⟩

theorem OrderedCutSpine.flat_tail (w : OrderedCutSpine k μ S i a R e x q B)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) (l) (hl : l < i) :
    (K.fubini (innerCutLaw x)).Eventually fun u => l < u := by
  have hE : K.Eventually (· ∈ (range e : Set (Point δ))) :=
    he _ ((Ideal.finiteSet ℕ).eventually_of_forall mem_range_self)
  have ht : K.Eventually fun j => l < j := he _ (w.cofinal l hl)
  apply K.eventually_mono (K.eventually_and hE ht)
  intro j hj
  obtain ⟨t,b,p⟩ := w.layers j hj.1
  exact p.finalSeg _ hj.2

theorem OrderedCutSpine.flat_limit (w : OrderedCutSpine k μ S i a R e x q B)
    (h : CutRowData k μ G C) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (hi : Order.IsSuccLimit i) (n : ℕ) (ρ) (hρ : ρ < k i) :
    (K.fubini (innerCutLaw x)).Eventually fun l => ρ < finStep (k l) (a+n+1) := by
  obtain ⟨j,hj,hj'⟩ := h.continuous i hi _ hρ
  exact (K.fubini (innerCutLaw x)).eventually_mono (w.flat_tail he j hj)
    fun l hl => (hj'.trans (h.strict hl)).trans (lt_finStep_succ _ _)

end InfinitaryCombinatorics.PCF

/-!
# The actual inner lengths at all owners on the original row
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
  {s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (a+n+1))}
  {Y : Point τ → Section D}
  {F : Point τ → Section (fun l => finStep (k l) (a+n+1))}

theorem OrderedCutSpine.schedule (w : OrderedCutSpine k μ S i a R e x q B)
    (h : CutRowData k μ G C) (n : ℕ) :
    ∃ D : Point δ → Cardinal.{u}, (∀ j, (D j).IsRegular) ∧
      (∀ j ∈ range e, D j = B j (n+1)) ∧
      ∀ j ∈ range e, HasTrueCofinality
        (frame (fun l => finStep (k l) (a+n+1)) (innerCutLaw x j)) (length (D j)) := by
  classical
  let D (j : Point δ) := if j ∈ range e then B j (n+1) else Order.succ (k j)
  have eq (j) (hj : j ∈ range e) : D j = B j (n+1) := if_pos hj
  have ht (j) (hj : j ∈ range e) : HasTrueCofinality
      (frame (fun l => finStep (k l) (a+n+1)) (innerCutLaw x j)) (length (D j)) := by
    rw [eq j hj]
    obtain ⟨t,b,p⟩ := w.layers j hj
    exact p.actual (n+1)
  refine ⟨D,?_,eq,ht⟩
  intro j
  by_cases hj : j ∈ range e
  · exact true_length_regular (fun l => finStep_regular (h.aleph l) (a+n))
      (Ideal.finiteSet_isProper.pushforward (x j)) (ht j hj)
  simpa only [D,if_neg hj] using isRegular_succ (h.aleph j)

/-- All three scales below have their actual lengths certified here;
the convention off the owner range is immaterial. -/
structure SplitRowLength (k : Point δ → Cardinal.{u}) (i : Point δ) (a n : ℕ)
    (e : ℕ → Point δ) (x : Point δ → ℕ → Point δ) (q : Point δ → Point δ)
    (B : Point δ → ℕ → Cardinal.{u}) (K : Ideal (Point δ))
    (D : Point δ → Cardinal.{u}) (τ : Cardinal.{u}) : Prop where
  law : SplitLaw K (innerCutLaw x) (range e) q
  owner : ∀ j ∈ range e, D j = B j (n+1)
  regular : ∀ j, (D j).IsRegular
  inner : ∀ j ∈ range e, HasTrueCofinality
    (frame (fun l => finStep (k l) (a+n+1)) (innerCutLaw x j)) (length (D j))
  outer : HasTrueCofinality (frame D K) (length τ)
  flat : HasTrueCofinality
    (frame (fun l => finStep (k l) (a+n+1)) (K.fubini (innerCutLaw x))) (length τ)
  bound : finStep (k i) (a+n+1) ≤ τ
  total : τ.IsRegular

end InfinitaryCombinatorics.PCF

/-!
# The finite-row club forces room at the actual composite length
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
  {s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (a+n+1))}
  {Y : Point τ → Section D}
  {F : Point τ → Section (fun l => finStep (k l) (a+n+1))}

theorem OrderedCutSpine.flat_bound (w : OrderedCutSpine k μ S i a R e x q B)
    (h : CutRowData k μ G C) (hs : S ⊆ C)
    (hk : K.IsProper) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (ht : HasTrueCofinality
      (frame (fun l => finStep (k l) (a+n+1)) (K.fubini (innerCutLaw x))) (length τ)) :
    finStep (k i) (a+n+1) ≤ τ := by
  have hW := (w.split hk he).proper_flat
  obtain ⟨V,hV,hl⟩ := exists_ultrafilterDual_ideal_extending _ hW
  have hx : CutLaw C i V :=
    ⟨hV,hl _ ((K.fubini (innerCutLaw x)).eventually_mono (w.flat_sites he)
      fun _ h => ⟨hs h.1,h.2⟩),fun l h => hl _ (w.flat_tail he l h)⟩
  have hi := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ C) hx.strict_limit)
  have hm := h.continuous.singular h.strict hi h.uncountable (h.large i)
  have ha (l) := finStep_regular (h.aleph l) (a+n)
  have hr := true_length_regular ha hW ht
  obtain ⟨u,hu,hc⟩ := (tcf_iff_strict_sequence ha hW hr).mp ht
  apply hx.pure h.singular h.aleph h.below h.continuous h.strict hi hm h.rows (a+n)
  apply (tcf_iff_strict_sequence ha hV.1 hr).mpr
  refine ⟨u,fun y z h => hl _ (hu h),fun v => ?_⟩
  obtain ⟨y,hy⟩ := hc v
  exact ⟨y,hl _ hy⟩

theorem OrderedCutSpine.lengths (w : OrderedCutSpine k μ S i a R e x q B)
    (h : CutRowData k μ G C) (hs : S ⊆ C) (n : ℕ)
    (hk : K.IsUltrafilterDual) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) :
    ∃ D τ, SplitRowLength k i a n e x q B K D τ := by
  obtain ⟨D,hD,hb,hd⟩ := w.schedule h n
  have hw := w.split hk.1 he
  obtain ⟨τ,hr,ht⟩ := ultra_tcf_indexed hD hk
  have ha (l) := finStep_regular (h.aleph l) (a+n)
  obtain ⟨Φ,hΦ⟩ := hw.order hD ha hd
  have hW := (hΦ.tcf hk.1 hw.proper_flat hD ha).mp ht
  exact ⟨D,τ,hw,hb,hD,hd,ht,hW,w.flat_bound h hs hk.1 he hW,hr⟩

end InfinitaryCombinatorics.PCF

/-!
# Witnesses for all three scale parameters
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
  {s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (a+n+1))}
  {Y : Point τ → Section D}
  {F : Point τ → Section (fun l => finStep (k l) (a+n+1))}

theorem SplitRowLength.scales (h : SplitRowLength k i a n e x q B K D τ)
    (hr : ∀ l, ℵ₀ ≤ k l) :
    ∃ (s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (a+n+1)))
      (Y : Point τ → Section D) (F : Point τ → Section (fun l => finStep (k l) (a+n+1))),
      (∀ j ∈ range e, RowScale (innerCutLaw x j) (s j)) ∧
      RowScale K Y ∧ RowScale (K.fubini (innerCutLaw x)) F := by
  have ha (l) := finStep_regular (hr l) (a+n)
  haveI (j : Point δ) : Nonempty (Point (finStep (k j) (a+n+1))) := point_nonempty (ha j)
  choose! s hs using fun j hj => row_scale_exists ha (h.law.inner j hj) (h.inner j hj)
  obtain ⟨Y,hY⟩ := row_scale_exists h.regular h.law.proper h.outer
  obtain ⟨F,hF⟩ := row_scale_exists ha h.law.proper_flat h.flat
  exact ⟨s,Y,F,hs,hY,hF⟩

theorem SplitRowLength.nu_lt (h : SplitRowLength k i a n e x q B K D τ)
    (m : ℕ) (hm : m < a+n) : finStep (k i) (m+1) < τ :=
  ((finStep_strictMono _) (Nat.succ_lt_succ hm)).trans_le h.bound

end InfinitaryCombinatorics.PCF

/-!
# Triple landing on every legal intermediate cofinality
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
  {s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (a+n+1))}
  {Y : Point τ → Section D}
  {F : Point τ → Section (fun l => finStep (k l) (a+n+1))}

/-- All scales and the law are supplied before choosing the
stationary set. It depends on the desired cofinality. -/
theorem OrderedCutSpine.landing (w : OrderedCutSpine k μ S i a R e x q B)
    (h : CutRowData k μ G C) (hi : Order.IsSuccLimit i)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (p : SplitRowLength k i a n e x q B K D τ)
    (hs : ∀ j ∈ range e, RowScale (innerCutLaw x j) (s j))
    (hY : RowScale K Y) (hF : RowScale (K.fubini (innerCutLaw x)) F)
    (hv : ν.IsRegular) (hg : k i < ν) (hl : ν < τ) :
    PcfProject.Stationary {α : Point τ | Order.cof (Iio α) = ν ∧
      ∃ (g : Point δ → Ordinal.{u}) (z : Section D),
      ScaleCut (K.fubini (innerCutLaw x)) F α g ∧
      ScaleCut (K.fubini (innerCutLaw x)) (flattenScale q s Y) α g ∧
      (∀ ρ < k i, (K.fubini (innerCutLaw x)).Eventually fun l => ρ < (g l).cof) ∧
      SplitBoundary K (innerCutLaw x) s z g ∧ ScaleCut K Y α (sectionOrd z) ∧
      K.Eventually fun j => ScaleCut (innerCutLaw x j) (s j) (z j) g} := by
  have hI : ℵ₀ ≤ #(Point δ) := h.uncountable.le.trans (mk_ord_toType _).ge
  haveI : Infinite (Point δ) := infinite_iff.mpr hI
  have hm := h.continuous.singular h.strict hi h.uncountable (h.large i)
  have hw : SplitScales K (innerCutLaw x) (range e) q s := ⟨p.law,hs⟩
  exact hw.common_landing hY hF (fun l => finStep_regular (h.aleph l) (a+n)) p.total
    hm (h.size i) (w.flat_limit h he hi n) hv hg hl

end InfinitaryCombinatorics.PCF

/-!
# Original stationary spines with every late fixed row inside the club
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
  {s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (a+n+1))}
  {Y : Point τ → Section D}
  {F : Point τ → Section (fun l => finStep (k l) (a+n+1))}

/-- Work inside the actual finite-row club *before* taking either
ladder. This is the hypothesis needed by the lower bound on the true
ambient length, not a claim that a later thinning preserves a law. -/
theorem FiniteRowClub.stationary_three_scales (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    ∃ C G a R d T, IsClub C ∧ CutRowData k μ G C ∧ T ⊆ StrictLimitPoints (S ∩ C) ∧
      PcfProject.Stationary T ∧
      PcfProject.Stationary {i ∈ StrictLimitPoints T | Order.IsSuccLimit i ∧
        Order.cof (Iio i) = ℵ₀ ∧ (k i).IsSingular ∧ (k i).ord.cof = ℵ₀ ∧
        ∃ t e c x q B, horizontalRow k 0 t < μ ∧ FirstGapLadder k μ T i t d e c ∧
          OrderedCutSpine k μ (S ∩ C) i a R e x q B} := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  obtain ⟨C,_,_,_,_,_,_,W⟩ := hf.receiver_data hm hd hu hk hb hg hc hw IsClub.univ
  have h := W.cutRowData hm hu hk hb hg hc hw
  have ht := stationary_inter_isClub
    (cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu) hS W.ambient
  obtain ⟨_,_,a,R,d,T,_,hT,hst,hres⟩ :=
    hf.stationary_ordered hm hd hu hk hb hg hc he hw hbad ht
  refine ⟨C,_,a,R,d,T,W.ambient,h,hT,hst,PcfProject.stationary_mono ?_ hres⟩
  rintro i ⟨hi,hrest⟩
  exact ⟨hi,isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ T) hi),hrest⟩

end InfinitaryCombinatorics.PCF
