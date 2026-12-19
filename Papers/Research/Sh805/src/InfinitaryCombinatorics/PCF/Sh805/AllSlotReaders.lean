import InfinitaryCombinatorics.PCF.Sh805.UniversalReaders

/-!
# Normalize low profiles on the exceptional heights of each original cut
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

def clipCut (y : ℕ → Point δ → Cardinal.{u}) (A : Point δ → ℕ)
    (r : ℕ) (l : Point δ) : Cardinal.{u} := y (min r (A l)) l

/-- For each fixed cut the agreement is on the original cofinite
ladder. We do not intersect these large sets over all cuts. -/
theorem LowCutLayer.clip_eq (p : LowCutLayer k S i R e y A) (r : ℕ) :
    ((Ideal.finiteSet ℕ).pushforward e).Eventually fun l => y r l = clipCut y A r l :=
  ((Ideal.finiteSet ℕ).pushforward e).eventually_mono (p.sweep.1 r) fun l h' =>
    congrArg (fun n => y n l) (min_eq_left h'.le).symm

theorem LowCutLayer.clip_rows (p : LowCutLayer k S i R e y A) :
    LowCutRows k i R e (clipCut y A) := by
  let D := (Ideal.finiteSet ℕ).pushforward e
  have hj : D.IsProper := Ideal.finiteSet_isProper.pushforward _
  have hr (r l) : (clipCut y A r l).IsRegular := p.rows.regular _ _
  refine ⟨hr,fun _ _ => p.rows.low _ _,?_,?_⟩
  · intro r ρ hρ
    exact D.eventually_mono (D.eventually_and (p.rows.large r ρ hρ) (p.clip_eq r))
      fun _ hl => hl.1.trans_eq hl.2
  intro r
  exact tcf_of_eventual_eq (p.rows.regular r) (hr r) hj
    (true_length_regular (p.rows.regular r) hj (p.rows.actual r)) (p.clip_eq r)
    (p.rows.actual r)

end InfinitaryCombinatorics.PCF

/-!
# Identical scale and identical proper cuts after normalization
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

/-- Choose a full family of representatives on the initially supplied
scale; the new family changes each of the same cuts only on a small set. -/
theorem normalized_cut_reps {Y : Point δ → Cardinal.{u}} {s : Point τ → Section Y}
    {z : ℕ → Point τ} {f : ℕ → Point δ → Ordinal.{u}}
    (ht : ∀ r, ScaleCut K s (z r) (f r))
    (ha : HeightDiverges K A) :
    (∀ r, ScaleCut K s (z r) (fun l => f (min r (A l)) l)) ∧
    (∀ r, K.Eventually fun l => f r l = f (min r (A l)) l) := by
  have he (r : ℕ) : K.Eventually fun l => f r l = f (min r (A l)) l :=
    K.eventually_mono (ha r) fun l h' =>
      congrArg (fun n => f n l) (min_eq_left h'.le).symm
  exact ⟨fun r => OrdinalProduct.ExactUpper.congr (ht r) (he r),he⟩

end InfinitaryCombinatorics.PCF

/-!
# Normalized representatives still form an authentic low layer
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

theorem LowCutLayer.normalized (p : LowCutLayer k S i R e y A) :
    LowCutLayer k S i R e (clipCut y A) A := by
  refine ⟨p.increasing,p.sites,p.finalSeg,p.clip_rows,⟨p.sweep.1,?_⟩,?_⟩
  · intro V hv hd g hg hl
    have hh := p.sweep.2 V hv hd g hg hl
    have he : V.Eventually fun l => y (g l) l = clipCut y A (g l) l :=
      V.eventually_mono hl fun l h' => congrArg (fun n => y n l) (min_eq_left h').symm
    have hr (l) := p.rows.regular (g l) l
    exact ⟨V.eventually_mono (V.eventually_and hh.1 he) fun _ h' => h'.1.trans_eq h'.2,
      tcf_of_eventual_eq hr (fun l => p.clip_rows.regular (g l) l) hv
        (true_length_regular hr hv hh.2) he hh.2⟩
  obtain ⟨n,ν,s,hs,hz⟩ := p.origin
  choose z f hf using hz
  have hn := normalized_cut_reps (fun r => (hf r).2.1) p.sweep.1
  refine ⟨n,ν,s,hs,fun r => ⟨z r,_,(hf r).1,hn.1 r,?_⟩⟩
  funext l
  exact congrFun (hf (min r (A l))).2.2 l

end InfinitaryCombinatorics.PCF

/-!
# A simultaneous assembly on the very same inner and outer ladders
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

theorem LowCutAssembly.normalized (z : LowCutAssembly k S i R e x v H q) :
    LowCutAssembly k S i R e x (fun j => clipCut (v j) (H j)) H q :=
  ⟨z.outer,z.cofinal,fun j hj => (z.layers j hj).normalized,z.addr,z.cells⟩

theorem cutProfile_clip (m : ℕ) (j : Point δ) :
    cutProfile (clipCut y A) A m j = cutProfile y A (min m (A j+1)) j := by
  cases m with
  | zero => simp [cutProfile,clipCut]
  | succ r =>
    have hm : min (r+1) (A j+1) = min r (A j)+1 := by omega
    rw [hm]
    rfl

theorem widthProfile_clip :
    widthProfile (fun j => clipCut (v j) (H j)) H q h =
      widthProfile v H q (fun l => min (h l) (H (q l) l + 1)) := by
  funext l
  exact cutProfile_clip _ _

end InfinitaryCombinatorics.PCF

/-!
# Genuine signed address tests agree through ownerwise truncation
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

theorem LowCutAssembly.cap_above (z : LowCutAssembly k S i R e x v H q)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) (M : Point δ → ℕ) :
    (K.fubini (innerCutLaw x)).Eventually fun l => M (q l) < H (q l) l := by
  have ht : K.Eventually (· ∈ (range e)) :=
    he _ ((Ideal.finiteSet ℕ).eventually_of_forall mem_range_self)
  apply K.eventually_mono ht
  intro j hj
  apply (innerCutLaw x j).eventually_mono ((innerCutLaw x j).eventually_and (z.cells j hj)
    ((z.layers j hj).sweep.1 (M j)))
  intro l hl
  rw [hl.1.1]
  exact hl.2

theorem LowCutAssembly.clip_test (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (h : Point δ → ℕ) (ξ : Cardinal.{u}) :
    (K.fubini (innerCutLaw x)).Eventually fun l =>
      ((q l,aboveSlot R (h l) (q l)) ∈ G ξ ↔
       (q l,aboveSlot R (min (h l) (H (q l) l+1)) (q l)) ∈ G ξ) := by
  choose M hM using hr.system.block_agreement hr.aleph hr.size hr.vertical ξ
  apply (K.fubini (innerCutLaw x)).eventually_mono (z.cap_above he M)
  intro l hl
  rcases le_or_gt (h l) (H (q l) l + 1) with hm|hm
  · rw [min_eq_left hm]
  rw [min_eq_right hm.le]
  cases heq : h l with
  | zero => omega
  | succ r =>
    exact (hM (q l) (q l) rfl (R + r) (by omega)).trans
      (hM (q l) (q l) rfl (R + H (q l) l) (by omega)).symm

end InfinitaryCombinatorics.PCF

/-!
# Truncating a raw address preserves true cofinality without changing the law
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

theorem LowCutAssembly.clip_iff (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (hu : U.IsProper) (hle : (K.fubini (innerCutLaw x)).Le U)
    (h : Point δ → ℕ) :
    HasTrueCofinality (frame (fun l => widthAssigned k R (q l,h l)) U) (length τ) ↔
    HasTrueCofinality (frame (fun l =>
      widthAssigned k R (q l,min (h l) (H (q l) l + 1))) U) (length τ) := by
  let p (l) := (q l,aboveSlot R (h l) (q l))
  let r (l) := (q l,aboveSlot R (min (h l) (H (q l) l + 1)) (q l))
  have ha := rowArray_regular hr.aleph
  have hp := rowArray_progressive hr.aleph hr.size
  have hi (s : Point δ × ℕ) : #(Point δ) < rowArray k s :=
    (hr.size s.1).trans (base_lt_horizontalRow k _ _)
  have h' (ξ) : U.Eventually fun l => (p l ∈ G ξ ↔ r l ∈ G ξ) :=
    hle _ (z.clip_test hr he h ξ)
  refine (hr.system.readout_iff ha hp hi hu p).trans (Iff.trans ?_
    (hr.system.readout_iff ha hp hi hu r).symm)
  constructor
  · intro hh
    exact ⟨U.eventually_mono (U.eventually_and (h' τ) hh.1) fun _ hl => hl.1.mp hl.2,
      fun ξ hξ => U.eventually_mono (U.eventually_and (h' ξ) (hh.2 ξ hξ))
        fun _ hl ht => hl.2 (hl.1.mpr ht)⟩
  intro hh
  exact ⟨U.eventually_mono (U.eventually_and (h' τ) hh.1) fun _ hl => hl.1.mpr hl.2,
    fun ξ hξ => U.eventually_mono (U.eventually_and (h' ξ) (hh.2 ξ hξ))
      fun _ hl ht => hl.2 (hl.1.mp ht)⟩

end InfinitaryCombinatorics.PCF

/-!
# Unrestricted height sections on arbitrary extensions with exact cut representatives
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

/-- Fix the representatives once, before choosing the outer ideal, the
extension and the height. There is no guard on the height. -/
theorem LowCutAssembly.all_slot_readers (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C) :
    ∃ y : Point δ → ℕ → Point δ → Cardinal.{u}, LowCutAssembly k S i R e x y H q ∧
    (∀ j ∈ range e, ∀ r, (innerCutLaw x j).Eventually fun l => v j r l = y j r l) ∧
    (∀ l r, y (q l) r l < k l) ∧
    ∀ K : Ideal (Point δ), K.IsProper → ((Ideal.finiteSet ℕ).pushforward e).Le K →
    ∀ U : Ideal (Point δ), U.IsProper → (K.fubini (innerCutLaw x)).Le U →
    (∀ M : Point δ → ℕ, U.Eventually fun l => ∀ r,
       k (x (q l) (M (q l))) < cutProfile (y (q l)) (H (q l)) r l) ∧
    ∀ h : Point δ → ℕ, ∀ τ : Cardinal.{u},
      HasTrueCofinality (frame (fun l => widthAssigned k R (q l,h l)) U) (length τ) ↔
      HasTrueCofinality (frame (widthProfile y H q h) U) (length τ) := by
  refine ⟨_,z.normalized,fun j hj r => (z.layers j hj).clip_eq r,
    fun l r => (z.layers _ (z.addr l)).clip_rows.low r l,?_⟩
  intro J hj he V hv hle
  constructor
  · intro M
    apply hle
    apply (J.fubini (innerCutLaw x)).eventually_mono (z.owner_floor hr.strict he M)
    intro l hl r
    rw [cutProfile_clip]
    exact hl _ (min_le_right _ _)
  intro g ν
  rw [widthProfile_clip]
  exact (z.clip_iff hr he hv hle g).trans
    (z.proper_capped_iff hr hj he hv hle (V.eventually_of_forall fun _ => min_le_right _ _))

end InfinitaryCombinatorics.PCF
