import InfinitaryCombinatorics.PCF.Sh805.StationaryPanelWitness
import InfinitaryCombinatorics.PCF.Sh805.TerminalFloorDichotomy

/-!
# Retain a single stationary floor at every refinement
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
theorem PersistentFloor.plateau (h : PersistentFloor k μ B R d)
    (hr : ReceiverData k μ C D B P r f)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k)
    (hc : ContinuousBelow k)
    (hRD : R ⊆ D) (hT : T ⊆ R) (ht : IsClub T) :
    TracePlateau k μ B (terminalFloor k B T d) d := by
  refine ⟨h.stationary hd hu hT ht,?_,?_,fun _ hx => hx.2⟩
  · exact fun x hx => hc.singular hg (hr.limits _ (hRD (hT hx.1))) hu (hk x)
  · exact fun n ρ hρ ho => hr.rows n ρ hρ
      (ho.mono fun _ hx => hr.sub (hRD (hT hx.1)))

theorem TracePlateau.anchor_step (h : TracePlateau k μ B C d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hB : JechSystem (rowArray k) B) :
    ∃ D, IsClub D ∧ ∀ i U, CutLaw (C ∩ D) i U →
      ∃ V b, TerminalPanel k μ B C i U V b := by
  classical
  obtain ⟨D,hD,hx⟩ := row_anchor_club hd hu hk hB h.stationary h.rows
  refine ⟨D,hD,?_⟩
  intro i U hu'
  have hi := strictLimitPoints_subset_of_dirSupClosed hD.dirSupClosed
    (hu'.enlarge inter_subset_right).strict_limit
  have aux (j : Point δ) : ∃ W, CutLaw C i W ∧
      (j ∈ (C ∩ D) ∩ Iio i → RowAnchor μ B j W) := by
    by_cases hj : j ∈ (C ∩ D) ∩ Iio i
    · obtain ⟨W,hw,ha⟩ := hx i hi j hj.1 hj.2
      exact ⟨W,hw,fun _ => ha⟩
    exact ⟨U,hu'.enlarge inter_subset_left,fun hz => (hj hz).elim⟩
  choose V hv ha using aux
  choose b _ hb using fun j => ultra_tcf_indexed (a := horizontalRow k 0)
    (fun t => rowArray_regular (fun x => (hu.trans (hk x)).le) (t,0)) (hv j).ultra
  exact ⟨V,b,hv,hb,U.eventually_mono hu'.sites
    (fun j hj => ⟨C,Subset.rfl,d,h,hv j,ha j hj⟩)⟩

end InfinitaryCombinatorics.PCF

/-!
# Construct a nested trace stack inside a persistent floor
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
structure FloorPanelStack (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (R : Set (Point δ)) (d : ℕ)
    (Y₀ : ℕ → Set (Point δ)) : Prop extends PanelStack k μ B R Y₀ where
  plateau : ∀ l, TracePlateau k μ B (Y₀ l) d
  support : ∀ l, Y₀ l ⊆ terminalFloor k B R d

theorem PersistentFloor.stack (h : PersistentFloor k μ B R d)
    (hr : ReceiverData k μ C D B P r f)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k)
    (hc : ContinuousBelow k)
    (hRD : R ⊆ D) (hR : IsClub R) :
    ∃ Y₀, FloorPanelStack k μ B R d Y₀ ∧
      ∃ A ⊆ R, IsClub A ∧ terminalFloor k B A d ⊆ ⋂ l, Y₀ l := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  let Z := {T : Set (Point δ) // IsClub T ∧ T ⊆ R}
  let F (T : Z) := terminalFloor k B T.val d
  have hp (T : Z) := h.plateau hr hd hu hk hg hc hRD T.property.2 T.property.1
  have aux (T : Z) : ∃ S : Z, F S ⊆ F T ∧
      ∀ i U, CutLaw (F S) i U → ∃ V b, TerminalPanel k μ B (F T) i U V b := by
    obtain ⟨L,hL,hx⟩ := (hp T).anchor_step hd hu hk hr.system
    refine ⟨⟨T.val ∩ L,T.property.1.inter hcf hL,inter_subset_left.trans T.property.2⟩,
      fun _ ht => ⟨ht.1.1,ht.2⟩,?_⟩
    exact fun i U hU => hx i U (hU.enlarge fun _ ht => ⟨⟨ht.1.1,ht.2⟩,ht.1.2⟩)
  choose a ha hb using aux
  let z : ℕ → Z := Nat.rec ⟨R,hR,Subset.rfl⟩ (fun _ => a)
  have hs (l) : F (z l) ⊆ terminalFloor k B R d :=
    fun _ ht => ⟨(z l).property.2 ht.1,ht.2⟩
  refine ⟨fun l => F (z l),⟨⟨antitone_nat_of_succ_le (fun l => ha (z l)),
    fun l _ ht => (hs l ht).1,fun l => hb (z l)⟩,fun l => hp (z l),hs⟩,
    ⋂ l, (z l).val,?_,IsClub.iInter hcf hω (fun l => (z l).property.1),?_⟩
  · exact (iInter_subset _ 0).trans (z 0).property.2
  exact fun _ ht => mem_iInter.mpr fun l => ⟨mem_iInter.mp ht.1 l,ht.2⟩

end InfinitaryCombinatorics.PCF

/-!
# Uniform test recovery for every admissible law at almost every site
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
/-- Sitewise recovery: first discard a single U-small set of sites, then
test all inner laws at those sites. The discarded set may depend on the
query and depth. -/
theorem StablePanelLaw.uniform_anchor (h : StablePanelLaw k μ B Y₀ i τ U)
    (hs : FloorPanelStack k μ B R d Y₀) (hdm : DominantTrace k μ B E R) (hRE : R ⊆ E)
    (hk : ∀ t, ℵ₀ ≤ k t) (hp : ∀ t, #(Point δ) < k t)
    (hw : ∀ t, pseudopower (omegaStep (k t)) = Order.succ (omegaStep (k t)))
    (hB : JechSystem (rowArray k) B)
    {p : ℕ × Cardinal.{u}} (he : U.Eventually (PureQuery μ B p)) :
    ∃ a, ∀ l ≥ a, U.Eventually fun j =>
      ∀ W, CutLaw (Y₀ l) i W → RowAnchor μ B j W → W.Eventually (PureQuery μ B p) := by
  classical
  have hu := (h.cut 0).ultra
  obtain ⟨a,ha⟩ := h.recovery hk hp hB hs.anti he
  refine ⟨a,?_⟩
  intro l hl
  let A (j : Point δ) (W : Ideal (Point δ)) :=
    CutLaw (Y₀ l) i W ∧ RowAnchor μ B j W ∧ ¬ W.Eventually (PureQuery μ B p)
  by_contra hen
  have hx : U.Eventually fun j => ∃ W, A j W := by
    apply U.eventually_mono ((hu.eventually_or_eventually_not _).resolve_left hen)
    intro j hj
    push Not at hj
    exact hj
  have aux (j : Point δ) : ∃ W, CutLaw (Y₀ l) i W ∧ ((∃ W, A j W) → A j W) := by
    by_cases hj : ∃ W, A j W
    · obtain ⟨W,hW⟩ := hj
      exact ⟨W,hW.1,fun _ => hW⟩
    exact ⟨U,h.cut l,fun hz => (hj hz).elim⟩
  choose V hV hA using aux
  choose b _ hb using fun j => ultra_tcf_indexed (a := horizontalRow k 0)
    (fun t => rowArray_regular hk (t,0)) (hV j).ultra
  have hv : TerminalPanel k μ B (Y₀ l) i U V b :=
    ⟨hV,hb,U.eventually_mono hx (fun j hj =>
      ⟨Y₀ l,Subset.rfl,d,hs.plateau l,hV j,(hA j hj).2.1⟩)⟩
  have top := (hdm _ _ _ ((h.cut l).enlarge (hs.sub l)) h.defect).2.1
  have ht := hv.flatten hk hp hw hB hu h.defect ((hs.sub l).trans hRE) top
  have hh := ha l hl _ (hv.join hu) ⟨h.defect.below,h.defect.missing,ht⟩ (hv.test_inclusion hu)
  have hh' := (Ideal.fubini_eventually_iff U V _).mp hh
  exact hu.1.not_eventually_of_forall_not
    (fun j hj => (hA j hj.1).2.2 hj.2) (U.eventually_and hx hh')

end InfinitaryCombinatorics.PCF

/-!
# A coordinatewise upper bound holding uniformly over all anchor choices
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
def BoundsAtSite (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (S : Set (Point δ))
    (i j : Point δ) (n : ℕ) (ν : Cardinal.{u}) : Prop :=
  (∃ W, CutLaw S i W ∧ RowAnchor μ B j W) ∧
  ∀ W, CutLaw S i W → RowAnchor μ B j W →
    (W.Eventually fun t => (t,n+1) ∈ B ν) ∧
    ∀ γ, HasTrueCofinality (frame (pairedRow k (fun _ => n)) W) (length γ) → γ ≤ ν

theorem StablePanelLaw.uniform_value (h : StablePanelLaw k μ B Y₀ i τ U)
    (hs : FloorPanelStack k μ B R d Y₀) (hdm : DominantTrace k μ B E R) (hRE : R ⊆ E)
    (hk : ∀ t, ℵ₀ ≤ k t) (hp : ∀ t, #(Point δ) < k t)
    (hw : ∀ t, pseudopower (omegaStep (k t)) = Order.succ (omegaStep (k t)))
    (hB : JechSystem (rowArray k) B)
    (hv : HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ν))
    (hl : ν < μ) :
    ∃ a, ∀ l ≥ a, U.Eventually fun j => BoundsAtSite k μ B (Y₀ l) i j n ν := by
  have hu := (h.cut 0).ultra
  have he : U.Eventually (PureQuery μ B (n,ν)) :=
    (pure_query_iff hu).mpr ⟨hl,pairedRow_generator hk hp hB hu hv⟩
  obtain ⟨a,ha⟩ := h.uniform_anchor hs hdm hRE hk hp hw hB he
  refine ⟨a,?_⟩
  intro l hle
  obtain ⟨V,b,hp'⟩ := h.panels l
  apply U.eventually_mono (U.eventually_and (ha _ hle) hp'.anchored)
  rintro j ⟨hj,_,_,_,_,_,hx⟩
  refine ⟨⟨V j,hp'.law j,hx⟩,?_⟩
  intro W hW hq
  have hit := ((pure_query_iff hW.ultra).mp (hj W hW hq)).2
  exact ⟨hit,fun _ ht => pairedRow_le_of_generator hk hp hB hW.ultra ht hit⟩

end InfinitaryCombinatorics.PCF

/-!
# Actual row equality, also on the profile of the same inner laws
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
theorem SameCappedValue.exact_below (h : SameCappedValue k μ n U W)
    (hk : ∀ t, ℵ₀ ≤ k t) (hw : W.IsUltrafilterDual)
    (hv : HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ν))
    (hl : ν < μ) :
    HasTrueCofinality (frame (pairedRow k (fun _ => n)) W) (length ν) := by
  obtain ⟨ρ,_,ht⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => n))
    (fun t => rowArray_regular hk (t,n+1)) hw
  have he := h _ _ hv ht
  rw [min_eq_right hl.le] at he
  have hlo : ρ ≤ μ := le_of_not_gt fun hρ => hl.ne (he.trans (min_eq_left hρ.le))
  exact (he.trans (min_eq_right hlo)).symm ▸ ht

def ReadsRowValue (k : Point δ → Cardinal.{u}) (n : ℕ) (ν : Cardinal.{u})
    (U : Ideal (Point δ)) (V : Point δ → Ideal (Point δ)) : Prop :=
  HasTrueCofinality (frame (pairedRow k (fun _ => n)) (U.fubini V)) (length ν) ∧
  ∀ a : Point δ → Cardinal.{u},
    (∀ j, HasTrueCofinality (frame (pairedRow k (fun _ => n)) (V j)) (length (a j))) →
    HasTrueCofinality (frame a U) (length ν)

theorem SameCappedValue.read_panel (h : SameCappedValue k μ n U (U.fubini V))
    (hk : ∀ t, ℵ₀ ≤ k t) (hp : ∀ t, #(Point δ) < k t) (hu : U.IsUltrafilterDual)
    (hx : TerminalPanel k μ B R i U V b)
    (hv : HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ν))
    (hl : ν < μ) : ReadsRowValue k n ν U V := by
  have ht := h.exact_below hk (hx.join hu).ultra hv hl
  refine ⟨ht,?_⟩
  intro a ha
  have hr (j) : (a j).IsRegular := by
    obtain ⟨ρ,hρ,hρ'⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => n))
      (fun t => rowArray_regular hk (t,n+1)) (hx.law j).ultra
    exact unique_tcf _ hρ' (ha j) ▸ hρ
  obtain ⟨γ,_,hγ⟩ := ultra_tcf_indexed hr hu
  have hf := fubini_tcf (a := pairedRow k (fun _ => n))
    (fun j => rowArray_regular hk (j,n+1)) (fun j => (hp j).trans (lt_finStep_succ _ _))
    V (fun x => (hx.law x).ultra) ha hu hγ
  exact unique_tcf _ hf ht ▸ hγ

end InfinitaryCombinatorics.PCF

/-!
# One set of good sites for all deeper competing laws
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
def DeepAnchorBound (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (Y₀ : ℕ → Set (Point δ))
    (i j : Point δ) (a n : ℕ) (ν : Cardinal.{u}) : Prop :=
  ∀ l ≥ a, ∀ W, CutLaw (Y₀ l) i W → RowAnchor μ B j W →
    (W.Eventually fun t => (t,n+1) ∈ B ν) ∧
    ∀ γ, HasTrueCofinality (frame (pairedRow k (fun _ => n)) W) (length γ) → γ ≤ ν

theorem BoundsAtSite.deep {l : ℕ} (h : BoundsAtSite k μ B (Y₀ l) i j n ν)
    (ha : Antitone Y₀) : DeepAnchorBound k μ B Y₀ i j l n ν := by
  intro m hm W hW hx
  exact h.2 W (hW.enlarge (ha hm)) hx

theorem DeepAnchorBound.weaken {l m : ℕ}
    (h : DeepAnchorBound k μ B Y₀ i j l n ν) (hle : l ≤ m) :
    DeepAnchorBound k μ B Y₀ i j m n ν :=
  fun _ ht => h _ (hle.trans ht)

/-- A whole U-large set works simultaneously for the displayed depths
in the first conjunct. Existence of actual panels is a separate field
of StablePanelLaw. -/
def FinitePanelScreen (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (Y₀ : ℕ → Set (Point δ))
    (i : Point δ) (U : Ideal (Point δ)) (τ : Cardinal.{u})
    (q : ℕ → Cardinal.{u}) (a N m : ℕ) : Prop :=
  (U.Eventually fun j => ∀ n ≥ a, n < N → DeepAnchorBound k μ B Y₀ i j m n (q n)) ∧
  ∀ n ≥ a, n < N → ∀ l ≥ m, ∀ V b, ExactPanel k μ B (Y₀ l) i U τ V b →
    ReadsRowValue k n (q n) U V

end InfinitaryCombinatorics.PCF

/-!
# Recover arbitrarily large finite windows under one outer law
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
theorem StablePanelLaw.screen (h : StablePanelLaw k μ B Y₀ i τ U)
    (hs : FloorPanelStack k μ B R d Y₀) (hdm : DominantTrace k μ B E R) (hRE : R ⊆ E)
    (hk : ∀ t, ℵ₀ ≤ k t) (hp : ∀ t, #(Point δ) < k t)
    (hw : ∀ t, pseudopower (omegaStep (k t)) = Order.succ (omegaStep (k t)))
    (hB : JechSystem (rowArray k) B) {a : ℕ}
    (hv : ∀ n ≥ a, HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length (q n)))
    (hl : ∀ n ≥ a, q n < μ) (N : ℕ) :
    ∃ m, FinitePanelScreen k μ B Y₀ i U τ q a N m := by
  induction N with
  | zero =>
      exact ⟨0,U.eventually_of_forall (fun _ _ _ hn => (Nat.not_lt_zero _ hn).elim),
        fun _ _ hn => (Nat.not_lt_zero _ hn).elim⟩
  | succ N ih =>
      obtain ⟨m,hx,hx'⟩ := ih
      by_cases hn : a ≤ N
      · obtain ⟨r,hr⟩ := h.uniform_value hs hdm hRE hk hp hw hB (hv N hn) (hl N hn)
        obtain ⟨t,ht⟩ := h.fixed N
        let D := max (max m r) t
        have hm : m ≤ D := (le_max_left _ _).trans (le_max_left _ _)
        have hr' : r ≤ D := (le_max_right _ _).trans (le_max_left _ _)
        refine ⟨D,U.eventually_mono (U.eventually_and hx (hr D hr')) ?_,?_⟩
        · intro j hj n ha hlt
          rcases (Nat.le_of_lt_succ hlt).eq_or_lt with rfl|hlt'
          · exact hj.2.deep hs.anti
          exact (hj.1 n ha hlt').weaken hm
        intro n ha hlt l hle V b hx''
        rcases (Nat.le_of_lt_succ hlt).eq_or_lt with rfl|hlt'
        · exact (ht l ((le_max_right _ _).trans hle) V b hx'').read_panel hk hp
            (h.cut 0).ultra hx''.toTerminalPanel (hv _ hn) (hl _ hn)
        exact hx' n ha hlt' l (hm.trans hle) V b hx''
      have hn' (n) (ha : a ≤ n) (hlt : n < N+1) : n < N :=
        (Nat.le_of_lt_succ hlt).lt_of_ne (fun he => hn (ha.trans_eq he))
      exact ⟨m,U.eventually_mono hx (fun _ hj n ha hlt => hj n ha (hn' n ha hlt)),
        fun n ha hlt => hx' n ha (hn' n ha hlt)⟩

end InfinitaryCombinatorics.PCF

/-!
# Exact named values strictly below the missing terminal label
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
structure FloorProfileWitness (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (Y₀ : ℕ → Set (Point δ))
    (d : ℕ) (i : Point δ) (τ : Cardinal.{u}) (U : Ideal (Point δ))
    (a : ℕ) (g : ℕ → Point δ) : Prop extends StablePanelLaw k μ B Y₀ i τ U where
  start : d ≤ a
  strict : ∀ n ≥ a, finStep (k (g n)) (n+1) < τ
  read : ∀ n ≥ a, HasTrueCofinality (frame (pairedRow k (fun _ => n)) U)
    (length (finStep (k (g n)) (n+1)))
  screens : ∀ N, ∃ m,
    FinitePanelScreen k μ B Y₀ i U τ (fun n => finStep (k (g n)) (n+1)) a N m

theorem StablePanelLaw.profile_witness (h : StablePanelLaw k μ B Y₀ i τ U)
    (hs : FloorPanelStack k μ B R d Y₀) (hdm : DominantTrace k μ B E R) (hRE : R ⊆ E)
    (hk : ∀ t, ℵ₀ ≤ k t) (hp : ∀ t, #(Point δ) < k t)
    (hw : ∀ t, pseudopower (omegaStep (k t)) = Order.succ (omegaStep (k t)))
    (hB : JechSystem (rowArray k) B)
    (hr : ∀ n : ℕ, ∀ ν < μ, OnSupport (fun j => finStep (k j) (n+1)) R ν →
      ν ∈ range (fun j => finStep (k j) (n+1))) :
    ∃ a g, FloorProfileWitness k μ B Y₀ d i τ U a g := by
  classical
  have hu := (h.cut 0).enlarge (hs.support 0)
  have dom := hdm _ _ _ ((h.cut 0).enlarge (hs.sub 0)) h.defect
  obtain ⟨a,ha,he⟩ := fixed_rows_strict hk hp hB h.defect.below
    (fun t ht => dom.1 t (hRE ht)) hr d
  letI : Nonempty (Point δ) := ⟨i⟩
  choose! g hl hv using fun n hn => he n hn U hu
  exact ⟨a,g,h,ha,hl,hv,h.screen hs hdm hRE hk hp hw hB
    (q := fun n => finStep (k (g n)) (n+1)) hv (fun n hn => (hl n hn).trans h.defect.below)⟩

end InfinitaryCombinatorics.PCF

/-!
# Stationary uncapped row recovery on a persistent floor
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
theorem PersistentFloor.saturation (h : PersistentFloor k μ B R d)
    (hr : ReceiverData k μ C D B P r f)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k)
    (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hRE : R ⊆ E) (hED : E ⊆ D) (hR : IsClub R) (hdm : DominantTrace k μ B E R) :
    ∃ Y₀, FloorPanelStack k μ B R d Y₀ ∧
      PcfProject.Stationary {i ∈ R | ∃ U τ a g, FloorProfileWitness k μ B Y₀ d i τ U a g} := by
  obtain ⟨Y,hy,A,hA,ha,hsub⟩ := h.stack hr hd hu hk hg hc (hRE.trans hED) hR
  refine ⟨Y,hy,?_⟩
  by_contra hn
  obtain ⟨X,hX,hx⟩ := (not_stationary_iff_exists_club_avoids _).mp hn
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  obtain ⟨i,U,τ,hU,ht⟩ := h (A ∩ X) (inter_subset_left.trans hA) (ha.inter hcf hX)
  have hi := strictLimitPoints_subset_of_dirSupClosed (ha.inter hcf hX).dirSupClosed
    (hU.enlarge (E := A ∩ X) fun _ h' => h'.1).strict_limit
  have hY : CutLaw (⋂ l, Y l) i U := hU.enlarge
    fun _ h' => hsub ⟨h'.1.1,h'.2⟩
  obtain ⟨W,hW⟩ := hy.stable hu hk hg hc hw hr.system hRE hdm hY ht
  obtain ⟨a,g,hg'⟩ := hW.profile_witness hy hdm hRE (fun j => (hu.trans (hk j)).le)
    (fun j => (mk_ord_toType δ).trans_lt (hk j)) hw hr.system
    (fun n ν hν ho => hr.rows n ν hν (ho.mono (hRE.trans (hED.trans hr.sub))))
  exact hx i hi.2 ⟨hA hi.1,W,τ,a,g,hg'⟩

end InfinitaryCombinatorics.PCF
