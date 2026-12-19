import InfinitaryCombinatorics.PCF.Sh805.RecurrentMargins
import InfinitaryCombinatorics.PCF.Sh805.SplitLowOrShift

/-!
# One actual terminal and positive-row schedule on the whole chosen stationary set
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
  {α : Point τ} {z : Section D} {g' : Point δ → Ordinal.{u}} {r l : ℕ}

noncomputable def sourceSchedule (k : Point δ → Cardinal.{u}) (a : ℕ) (j : Point δ) (n : ℕ) :
    Cardinal.{u} := horizontalRow k (aboveSlot a n j) j

theorem SimultaneousFirstBlock.label_size
    (p : SimultaneousFirstBlock k μ S i t a R e c b)
    (h : CutRowData k μ G C) (n : ℕ) : (c n).IsRegular ∧ δ < c n := by
  refine ⟨true_length_regular (fun j => rowArray_regular h.aleph (j,aboveSlot a n j))
    (Ideal.finiteSet_isProper.pushforward _) (p.actual n),?_⟩
  refine (h.large i).trans ((lt_omegaStep _).trans ?_)
  cases n with
  | zero => exact (lt_omegaStep _).trans p.higher
  | succ n => exact (lt_finStep_succ _ _).trans_le (p.late n).1

theorem slot_margin_input (hd : δ.IsRegular) (h : CutRowData k μ G C)
    (ht : ∀ j ∈ T, ∃ t e c b, horizontalRow k 0 t < μ ∧
      SimultaneousFirstBlock k μ S j t a R e c b) :
    ∃ x B, MarginInput T (sourceSchedule k a) B x ∧
      ∀ j ∈ T, ∃ t b, horizontalRow k 0 t < μ ∧
        SimultaneousFirstBlock k μ S j t a R (x j) (B j) b := by
  classical
  letI := point_nonempty hd
  choose! t x c b hp using ht
  let B (j : Point δ) := if j ∈ T then c j else sourceSchedule k a j
  have hb (j) (hj : j ∈ T) : B j = c j := if_pos hj
  have hf (j n) : (sourceSchedule k a j n).IsRegular ∧ δ < sourceSchedule k a j n :=
    ⟨rowArray_regular h.aleph (j,aboveSlot a n j),
      (h.large j).trans (base_lt_horizontalRow _ _ _)⟩
  refine ⟨x,B,⟨hf,?_,fun i hi m => ((hp i hi).2.sites m).2,
    fun i hi => (hp i hi).2.finalSeg,?_⟩,?_⟩
  · intro j n
    by_cases hj : j ∈ T
    · rw [hb j hj]
      exact (hp j hj).2.label_size h n
    simpa only [B,if_neg hj] using hf j n
  · intro i hi K hk he n
    rw [hb i hi]
    exact (hp i hi).2.stable K hk he n
  intro j hj
  rw [hb j hj]
  exact ⟨t j,b j,hp j hj⟩

end InfinitaryCombinatorics.PCF

/-!
# A single returned ladder for every slot, with the original inner spine frozen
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
  {α : Point τ} {z : Section D} {g' : Point δ → Ordinal.{u}} {r l : ℕ}

/-- The owner ladder e is built by the simultaneous generator
reflection; it is not required to be the originally given ladder x i. -/
structure ReturnedCutSpine (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (S T : Set (Point δ)) (i t : Point δ) (a R : ℕ) (e : ℕ → Point δ)
    (x : Point δ → ℕ → Point δ) (q : Point δ → Point δ)
    (B : Point δ → ℕ → Cardinal.{u}) (b : ℕ → Cardinal.{u}) : Prop extends
    OrderedCutSpine k μ S i a R e x q B where
  returned : ReturnedMargins T B i e
  input : MarginInput T (sourceSchedule k a) B x
  self : SimultaneousFirstBlock k μ S i t a R (x i) (B i) b

theorem ReturnedMargins.spine (h : ReturnedMargins T B i e)
    (hp : MarginInput T (sourceSchedule k a) B x)
    (hi : SimultaneousFirstBlock k μ S i t a R (x i) (B i) b)
    (ht : ∀ j ∈ T, ∃ u d, horizontalRow k 0 u < μ ∧
        SimultaneousFirstBlock k μ S j u a R (x j) (B j) d) :
    ∃ q, ReturnedCutSpine k μ S T i t a R e x q B b := by
  obtain ⟨q,hq,hc⟩ := low_cut_owner (x := x) h.increasing
    (fun m => (Ideal.finiteSet ℕ).eventually_of_forall (hp.below _ (h.sites m).1))
    (fun m => hp.reaches _ (h.sites m).1)
  refine ⟨q,⟨fun m => (h.sites m).2,h.tails,?_,hq,?_⟩,h,hp,hi⟩
  · rintro _ ⟨m,rfl⟩
    obtain ⟨u,d,_,p⟩ := ht _ (h.sites m).1
    exact ⟨u,d,p⟩
  rintro _ ⟨m,rfl⟩
  exact hc m

end InfinitaryCombinatorics.PCF

/-!
# Return on a club within the actual stationary family of inner witnesses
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
  {α : Point τ} {z : Section D} {g' : Point δ → Ordinal.{u}} {r l : ℕ}

theorem choose_return_spine (hd : δ.IsRegular) (h : CutRowData k μ G C)
    (hst : PcfProject.Stationary T)
    (ht : ∀ j ∈ T, ∃ t e c b, horizontalRow k 0 t < μ ∧
      SimultaneousFirstBlock k μ S j t a R e c b) :
    ∃ x B, PcfProject.Stationary {i ∈ T | ∃ t e q b, horizontalRow k 0 t < μ ∧
      ReturnedCutSpine k μ S T i t a R e x q B b} := by
  obtain ⟨x,B,hp,hT⟩ := slot_margin_input hd h ht
  refine ⟨x,B,PcfProject.stationary_mono ?_ (hp.stationary hd h.uncountable hst)⟩
  rintro i ⟨hi,e,h⟩
  obtain ⟨t,b,ht,hi'⟩ := hT i hi
  obtain ⟨q,hq⟩ := h.spine hp hi' hT
  exact ⟨hi,t,e,q,b,ht,hq⟩

end InfinitaryCombinatorics.PCF

/-!
# The genuine terminal and every genuine late row stay high on the same sum law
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
  {α : Point τ} {z : Section D} {g' : Point δ → Ordinal.{u}} {r l : ℕ}

theorem ReturnedCutSpine.true_slot (w : ReturnedCutSpine k μ S T i t a R e x q B b)
    (hk : K.IsUltrafilterDual) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) (n : ℕ) :
    ∃ τ, B i n ≤ τ ∧
      HasTrueCofinality (frame (fun j => B j n) K) (length τ) ∧
      HasTrueCofinality (frame (fun l => sourceSchedule k a l n)
        (K.fubini (innerCutLaw x))) (length τ) := by
  have hl := w.split hk.1 he
  have hr (j) := (w.input.labels j n).1
  have hs (j) := (w.input.factors j n).1
  have ht (j) (hj : j ∈ range e) : HasTrueCofinality
      (frame (fun l => sourceSchedule k a l n) (innerCutLaw x j)) (length (B j n)) := by
    obtain ⟨u,d,h⟩ := w.layers j hj
    exact h.actual n
  obtain ⟨τ,_,hv⟩ := ultra_tcf_indexed hr hk
  obtain ⟨Φ,hΦ⟩ := hl.order hr hs ht
  exact ⟨τ,w.returned.lower K hk he n τ hv,hv,(hΦ.tcf hk.1 hl.proper_flat hr hs).mp hv⟩

theorem ReturnedCutSpine.terminal (w : ReturnedCutSpine k μ S T i t a R e x q B b)
    (hk : K.IsUltrafilterDual) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) :
    ∃ τ, omegaStep (omegaStep (k i)) < τ ∧ B i 0 ≤ τ ∧
      HasTrueCofinality (frame (fun j => B j 0) K) (length τ) ∧
      HasTrueCofinality (frame (horizontalRow k 0) (K.fubini (innerCutLaw x))) (length τ) := by
  obtain ⟨τ,hb,hK,hW⟩ := w.true_slot hk he 0
  exact ⟨τ,w.self.higher.trans_le hb,hb,hK,hW⟩

end InfinitaryCombinatorics.PCF

/-!
# Lengths of all the prescribed split systems on this returned ladder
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
  {α : Point τ} {z : Section D} {g' : Point δ → Ordinal.{u}} {r l : ℕ}

theorem ReturnedCutSpine.flat_high (w : ReturnedCutSpine k μ S T i t a R e x q B b)
    (hk : K.IsUltrafilterDual) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (ht : HasTrueCofinality (frame (fun l => finStep (k l) (a+n+1))
      (K.fubini (innerCutLaw x))) (length τ)) : B i (n+1) ≤ τ := by
  obtain ⟨σ,hσ,_,hs⟩ := w.true_slot hk he (n+1)
  exact hσ.trans_eq (unique_tcf _ hs ht)

theorem ReturnedCutSpine.floor (w : ReturnedCutSpine k μ S T i t a R e x q B b)
    (hk : K.IsUltrafilterDual) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (p : SplitRowLength k i a n e x q B K D τ) :
    finStep (k t) (a+n+1) ≤ τ ∧ omegaStep (k i) < τ := by
  have h := w.flat_high hk he p.flat
  exact ⟨(w.self.lower n).trans h,
    ((lt_finStep_succ _ _).trans_le (w.self.late n).1).trans_le h⟩

end InfinitaryCombinatorics.PCF

/-!
# Eliminate the earlier-row alternative on this unextended flattened law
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
  {α : Point τ} {z : Section D} {g' : Point δ → Ordinal.{u}} {r l : ℕ}

/-- Crucially this conclusion holds on W itself, although the
individual D j are only Fréchet laws. No disintegration of arbitrary
ultrafilters above W is used. -/
theorem ReturnedCutSpine.clean (w : ReturnedCutSpine k μ S T i t a R e x q B b)
    (ha : ∀ j, ℵ₀ ≤ k j)
    (hk : K.IsUltrafilterDual) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (ho : EarlyFlatOmission k i (K.fubini (innerCutLaw x)) a R') (hr : R' ≤ r)
    (hs : ∀ j ∈ range e, RowScale (innerCutLaw x j) (s j))
    (p : SplitCutReadings K (innerCutLaw x) s Y F α z g' (k i) (finStep (k i) (r+1))) :
    (K.fubini (innerCutLaw x)).Eventually fun l => (g' l).cof < k l := by
  by_contra hn
  obtain ⟨m,_,_,ht⟩ := w.earlier_read ha hk (w.split hk.1 he) hs p hn
  have hal : a < m := lt_of_not_ge (fun hma => ho r hr m hma ht)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hal.le
  have hb := w.flat_high hk he ht
  exact (finStep_lt_omegaStep (k i) (r+1)).not_ge
    (((lt_finStep_succ _ _).le.trans (w.self.late l).1).trans hb)

end InfinitaryCombinatorics.PCF

/-!
# Every late row and all sufficiently late first-block cut cofinalities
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
  {α : Point τ} {z : Section D} {g' : Point δ → Ordinal.{u}} {r l : ℕ}

/-- There is no dependence of the threshold on the choice of row,
scales or endpoint. There is no restriction r < a+n. -/
theorem ReturnedCutSpine.stationary_clean (w : ReturnedCutSpine k μ S T i t a R e x q B b)
    (h : CutRowData k μ G C) (hi : Order.IsSuccLimit i)
    (hk : K.IsUltrafilterDual) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) :
    ∃ R', ∀ r ≥ R', ∀ n D τ, SplitRowLength k i a n e x q B K D τ →
      ∀ (s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (a+n+1)))
        (Y : Point τ → Section D) (F : Point τ → Section (fun l => finStep (k l) (a+n+1))),
      (∀ j ∈ range e, RowScale (innerCutLaw x j) (s j)) →
      RowScale K Y → RowScale (K.fubini (innerCutLaw x)) F →
      PcfProject.Stationary {α : Point τ | ∃ (g : Point δ → Ordinal.{u}) (z : Section D),
        SplitCutReadings K (innerCutLaw x) s Y F α z g (k i) (finStep (k i) (r+1)) ∧
        SplitBoundary K (innerCutLaw x) s z g ∧
        ScaleCut (K.fubini (innerCutLaw x)) (flattenScale q s Y) α g ∧
        (K.fubini (innerCutLaw x)).Eventually fun l => (g l).cof < k l} := by
  obtain ⟨R',ho⟩ := early_flat_omission k i (K.fubini (innerCutLaw x)) a
  refine ⟨R',?_⟩
  intro r hr n D τ p s Y F hs hY hF
  have hl := (finStep_lt_omegaStep (k i) (r+1)).trans (w.floor hk he p).2
  refine PcfProject.stationary_mono ?_ (w.profiled_landing h hi he p hs hY hF
    (finStep_regular (h.aleph i) r) (lt_finStep_succ _ _) hl)
  rintro α ⟨_,g,z,hc,hb,hf⟩
  exact ⟨g,z,hc,hb,hf,w.clean h.aleph hk he ho hr hs hc⟩

end InfinitaryCombinatorics.PCF

/-!
# Simultaneous true lower bounds on returned original ladders under failure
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
  {α : Point τ} {z : Section D} {g' : Point δ → Ordinal.{u}} {r l : ℕ}

/-- The inner schedules x and B precede the selection of i and e.
In particular, both the terminal and all late positive rows have true
large readings on one flattened law for each outer ultra extension. -/
theorem FiniteRowClub.stationary_all_high_return (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    ∃ C G a R T x B, IsClub C ∧ CutRowData k μ G C ∧
      T ⊆ StrictLimitPoints (S ∩ C) ∧ PcfProject.Stationary T ∧
      PcfProject.Stationary {i ∈ T | Order.IsSuccLimit i ∧
        Order.cof (Iio i) = ℵ₀ ∧ (k i).IsSingular ∧ (k i).ord.cof = ℵ₀ ∧
        ∃ t e q b, horizontalRow k 0 t < μ ∧
          ReturnedCutSpine k μ (S ∩ C) T i t a R e x q B b} := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  obtain ⟨C,_,_,_,_,_,_,W⟩ := hf.receiver_data hm hd hu hk hb hg hc hw IsClub.univ
  have h := W.cutRowData hm hu hk hb hg hc hw
  have ht := stationary_inter_isClub
    (cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu) hS W.ambient
  obtain ⟨a,R,hR⟩ := hf.stationary_first_block hm hd hu hk hb hg hc he hw hbad ht
  let T := {j ∈ StrictLimitPoints (S ∩ C) | Order.cof (Iio j) = ℵ₀ ∧
    (k j).IsSingular ∧ (k j).ord.cof = ℵ₀ ∧
    ∃ t e c b, horizontalRow k 0 t < μ ∧
      SimultaneousFirstBlock k μ (S ∩ C) j t a R e c b}
  have hs : PcfProject.Stationary T := hR
  obtain ⟨x,B,hv⟩ := choose_return_spine (a := a) (R := R) (S := S ∩ C)
    hd h hs (fun _ hj => hj.2.2.2.2)
  refine ⟨C,_,a,R,T,x,B,W.ambient,h,fun _ h => h.1,hs,PcfProject.stationary_mono ?_ hv⟩
  rintro i ⟨hi,hrest⟩
  exact ⟨hi,isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) hi.1),hi.2.1,hi.2.2.1,hi.2.2.2.1,hrest⟩

end InfinitaryCombinatorics.PCF
