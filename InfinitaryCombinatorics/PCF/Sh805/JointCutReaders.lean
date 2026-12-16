import InfinitaryCombinatorics.PCF.Sh805.MixedLowCuts

/-!
# The weakest guard on a joint law fixing its station projection
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X : Type u} {J : Ideal I} {E : Set I} {D : I → Ideal X}
  {L : Ideal X} {P : Ideal (X × ℕ)} {π : X → I}
  {a : X → Cardinal.{u}} {δ τ : Cardinal.{u}}

/-- A small family of stations may be discarded with all their slots.
No smallness in the height direction is imposed. -/
def stationCylinder (L : Ideal X) : Ideal (X × ℕ) where
  Small A := L.Small fun l => ∃ r, A (l,r)
  empty_small := L.subset_small L.empty_small fun _ h => h.choose_spec
  subset_small h f := L.subset_small h fun _ hh => ⟨_,f _ hh.choose_spec⟩
  union_small h h' := by
    apply L.subset_small (L.union_small h h')
    rintro l ⟨r,hr|hr⟩
    · exact Or.inl ⟨r,hr⟩
    exact Or.inr ⟨r,hr⟩

theorem stationCylinder_le :
    (stationCylinder L).Le P ↔ L.Le (P.pushforward Prod.fst) := by
  constructor
  · intro h A hA
    apply h
    exact L.subset_small hA fun _ hh => hh.choose_spec
  intro h A hA
  exact P.subset_small (h _ hA) fun p hp => ⟨p.2,hp⟩

theorem stationCylinder_project (L : Ideal X) :
    (stationCylinder L).pushforward Prod.fst = L := by
  apply Ideal.ext
  intro A
  exact ⟨fun h => L.subset_small h fun _ hx => ⟨0,hx⟩,
    fun h => L.subset_small h fun _ hx => hx.choose_spec⟩

theorem stationCylinder_proper (h : L.IsProper) : (stationCylinder L).IsProper :=
  fun hh => h (L.subset_small hh fun _ _ => ⟨0,trivial⟩)

end InfinitaryCombinatorics.PCF

/-!
# Splitting by owner after adding a completely free height coordinate
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X : Type u} {J : Ideal I} {E : Set I} {D : I → Ideal X}
  {L : Ideal X} {P : Ideal (X × ℕ)} {π : X → I}
  {a : X → Cardinal.{u}} {δ τ : Cardinal.{u}}

theorem SplitLaw.cylinder (w : SplitLaw J D E π) :
    SplitLaw J (fun i => stationCylinder (D i)) E (fun p => π p.1) := by
  refine ⟨w.proper,w.large,fun i hi => stationCylinder_proper (w.inner i hi),?_⟩
  intro i hi
  exact (D i).subset_small (w.cells i hi) fun _ hh => hh.choose_spec

theorem split_cylinder_le (hl : (J.fubini D).Le (P.pushforward Prod.fst)) :
    (J.fubini (fun i => stationCylinder (D i))).Le P :=
  stationCylinder_le.mpr hl

theorem stationCylinder_push {U : Ideal (X × ℕ)} (hu : (stationCylinder L).Le U) :
    L.Le (U.pushforward Prod.fst) := stationCylinder_le.mp hu

end InfinitaryCombinatorics.PCF

/-!
# Extending each genuine inner scale to the cylinder of all slots
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X : Type u} {J : Ideal I} {E : Set I} {D : I → Ideal X}
  {L : Ideal X} {P : Ideal (X × ℕ)} {π : X → I}
  {a : X → Cardinal.{u}} {δ τ : Cardinal.{u}}

theorem stationCylinder_read (hl : L.IsProper) (ha : ∀ x, (a x).IsRegular)
    (hi : ℵ₀ ≤ δ) (hx : #X ≤ δ)
    (hp : L.Eventually fun x => δ < a x)
    (ht : HasTrueCofinality (frame a L) (length τ)) :
    HasTrueCofinality (frame (fun p => a p.1) (stationCylinder L)) (length τ) := by
  let b (x : X) := max (Order.succ δ) (a x)
  have hb (x) : (b x).IsRegular := by
    dsimp [b]
    rcases le_total (Order.succ δ) (a x) with h|h
    · rw [max_eq_right h]
      exact ha _
    rw [max_eq_left h]
    exact isRegular_succ hi
  have hm (x) : δ < b x := (Order.lt_succ δ).trans_le (le_max_left _ _)
  have he : L.Eventually fun x => a x = b x :=
    L.eventually_mono hp fun _ h' => (max_eq_right (Order.succ_le_of_lt h')).symm
  have hr := true_length_regular ha hl ht
  have ht' := tcf_of_eventual_eq ha hb hl hr he ht
  have hp' (x) : #X < b x := hx.trans_lt (hm x)
  have hX : #(X × ℕ) ≤ δ := by
    simp only [mk_prod,mk_nat,lift_uzero,lift_aleph0]
    exact (mul_le_mul' hx hi).trans_eq (mul_eq_self hi)
  obtain ⟨B,hB⟩ := jech_9_5 hb hp'
  have hc := stationCylinder_proper hl
  have hq : L.Le ((stationCylinder L).pushforward Prod.fst) :=
    stationCylinder_push (fun _ h' => h')
  refine tcf_of_eventual_eq (fun z => hb z.1) (fun z => ha z.1) hc hr
    (hq _ (L.eventually_mono he fun _ h' => h'.symm)) ?_
  obtain ⟨hy,hn⟩ := (hB.readout_iff hb hp' hp' hl id).mp ht'
  exact (hB.readout_iff hb hp' (fun x => hX.trans_lt (hm x)) hc Prod.fst).mpr
    ⟨hq _ hy,fun _ h' => hq _ (hn _ h')⟩

end InfinitaryCombinatorics.PCF

/-!
# The two fixed tables on station-height pairs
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

noncomputable section

def pairOwner (q : Point δ → Point δ) (p : Point δ × ℕ) : Point δ × ℕ := (q p.1,p.2)

def jointLow (v : Point δ → ℕ → Point δ → Cardinal.{u})
    (H : Point δ → Point δ → ℕ) (q : Point δ → Point δ) (p : Point δ × ℕ) :
    Cardinal.{u} :=
  cutProfile (clipCut (v (q p.1)) (H (q p.1))) (H (q p.1)) p.2 p.1

end

theorem LowCutAssembly.joint_bounds (z : LowCutAssembly k S i R e x v H q)
    (p : Point δ × ℕ) :
    (jointLow v H q p).IsRegular ∧ jointLow v H q p < k p.1 :=
  (z.normalized.layers _ (z.addr _)).bound _ _

theorem LowCutAssembly.joint_progressive (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (hl : (K.fubini (innerCutLaw x)).Le (P.pushforward Prod.fst)) :
    P.Eventually fun p => #(Point δ × ℕ) < jointLow v H q p := by
  have hh := z.owner_floor hr.strict he (fun _ => 0)
  have h' : P.Eventually fun p => ∀ r ≤ H (q p.1) p.1 + 1,
      k (x (q p.1) 0) < cutProfile (v (q p.1)) (H (q p.1)) r p.1 := hl _ hh
  apply P.eventually_mono h'
  intro p hp
  rw [jointLow,cutProfile_clip]
  exact (hr.pair_small.trans_lt (hr.large _)).trans (hp _ (min_le_right _ _))

end InfinitaryCombinatorics.PCF

/-!
# Joint laws of finite width over each owner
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

theorem LowCutAssembly.joint_width (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C) (hk : K.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) (hp : P.IsProper)
    (hl : (K.fubini (innerCutLaw x)).Le (P.pushforward Prod.fst))
    (hm : P.Eventually fun p => p.2 ≤ M (q p.1)) :
    HasTrueCofinality (frame (widthAssigned k R) (P.pushforward (pairOwner q))) (length τ) ↔
    HasTrueCofinality (frame (jointLow v H q) P) (length τ) := by
  let a r := cutSubstitute (fun j => clipCut (v j) (H j)) H q (fun _ => r)
  have ha (r l) := (z.normalized.bound (fun _ => r) l).1
  apply (z.split hk he).cylinder.width_tcf
    (A := widthAssigned k R) (B := fun r p => a r p.1)
    (M := M) (g := Prod.snd) hp (split_cylinder_le hl) hm
    (fun p => rowArray_regular hr.aleph (p.1,aboveSlot R p.2 p.1))
    (fun r p => ha r p.1)
  intro j hj r
  have hd : (innerCutLaw x j).IsProper := Ideal.finiteSet_isProper.pushforward _
  have hz : (innerCutLaw x j).Eventually fun l => δ < a r l := by
    apply (innerCutLaw x j).eventually_mono ((innerCutLaw x j).eventually_and
      (z.cells j hj) ((z.layers j hj).capped_floor hr.strict 0))
    intro l h'
    simp only [a,cutSubstitute,h'.1.1,cutProfile_clip]
    exact (hr.large _).trans (h'.2 _ (min_le_right _ _))
  exact stationCylinder_read hd (ha r) hr.uncountable.le (mk_ord_toType _).le hz
    (z.normalized.inner (fun _ => r) j hj)

end InfinitaryCombinatorics.PCF

/-!
# Escaping joint laws read the original terminal value over the owners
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

theorem LowCutAssembly.joint_escape (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C) (hk : K.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) (hp : P.IsProper)
    (hl : (K.fubini (innerCutLaw x)).Le (P.pushforward Prod.fst))
    (hg : ∀ M : Point δ → ℕ, P.Eventually fun p => M (q p.1) < p.2) :
    HasTrueCofinality (frame (horizontalRow k 0)
      (P.pushforward fun p => q p.1)) (length τ) ↔
    HasTrueCofinality (frame (jointLow v H q) P) (length τ) := by
  let D (j) := escapeGate (stationCylinder (innerCutLaw x j)) Prod.snd univ
  have w := (z.split hk he).cylinder
  have hz : P.Eventually (· ∈ (univ : Set (Point δ × ℕ))) :=
    P.eventually_of_forall fun _ => trivial
  have hle := split_cylinder_le hl
  have w' := w.escape_split (g := Prod.snd) hp hle hz hg
  have hl' := w.escape_le (g := Prod.snd) hle hz hg
  have ha (j) : (horizontalRow k 0 j).IsRegular := rowArray_regular hr.aleph (j,0)
  have hb (p) := (z.joint_bounds p).1
  apply w'.extension_iff hp hl' ha hb
  intro j hj
  have hc : (D j).Eventually fun p => q p.1 = j := w'.cells j hj
  have hd : HeightDiverges (D j) Prod.snd := escapeGate_diverges _ _ _
  have hd' : HeightDiverges (D j) (fun p => p.2 - 1) := by
    intro n
    exact (D j).eventually_mono (hd (n+1)) fun p h' => by
      change n+1 < p.2 at h'
      change n < p.2 - 1
      omega
  have hl'' : (innerCutLaw x j).Le ((D j).pushforward Prod.fst) :=
    stationCylinder_push (escapeGate_le _ _ _)
  have ht := (z.layers j hj.1).mixed_read hr hr.pair_small hj.2 hl'' hd'
  refine tcf_of_eventual_eq (fun p =>
    (z.layers j hj.1).clip_rows.regular (p.2 - 1) p.1) hb hj.2 (ha j) ?_ ht
  apply (D j).eventually_mono ((D j).eventually_and hc (hd 0))
  rintro ⟨l,r⟩ ⟨hc',hr'⟩
  change q l = j at hc'
  cases r with
  | zero => exact (Nat.lt_irrefl 0 hr').elim
  | succ n =>
    simp only [jointLow,hc',cutProfile,Nat.succ_sub_one]

end InfinitaryCombinatorics.PCF

/-!
# The upper paired product with a height escaping every owner bound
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

theorem CutRowData.joint_escape_top (hr : CutRowData k μ G C) (hp : P.IsProper)
    (hg : ∀ M : Point δ → ℕ, P.Eventually fun p => M (q p.1) < p.2) :
    HasTrueCofinality (frame (widthAssigned k R) (P.pushforward (pairOwner q))) (length τ) ↔
    HasTrueCofinality (frame (horizontalRow k 0)
      (P.pushforward fun p => q p.1)) (length τ) := by
  let r (p : Point δ × ℕ) := (p.1,aboveSlot R p.2 p.1)
  let t (j : Point δ) := (j,(0 : ℕ))
  have ha := rowArray_regular hr.aleph
  have hprog := rowArray_progressive hr.aleph hr.size
  have hi (y : Point δ × ℕ) : #(Point δ) < rowArray k y :=
    (hr.size y.1).trans (base_lt_horizontalRow k _ _)
  have h' (ξ) : P.Eventually fun p => (r (pairOwner q p) ∈ G ξ ↔ t (q p.1) ∈ G ξ) := by
    choose M hM using hr.system.block_agreement hr.aleph hr.size hr.vertical ξ
    apply P.eventually_mono (hg M)
    rintro ⟨l,n⟩ hn
    change M (q l) < n at hn
    cases n with
    | zero => exact (Nat.not_lt_zero _ hn).elim
    | succ n =>
      exact hM (q l) (q l) rfl (R+n) ((Nat.le_of_lt_succ hn).trans (Nat.le_add_left _ _))
  refine (hr.system.readout_iff ha hprog hprog (hp.pushforward _) r).trans
    (Iff.trans ?_ (hr.system.readout_iff ha hprog hi (hp.pushforward _) t).symm)
  constructor
  · intro h
    exact ⟨P.eventually_mono (P.eventually_and (h' τ) h.1) fun _ hx => hx.1.mp hx.2,
      fun ξ hξ => P.eventually_mono (P.eventually_and (h' ξ) (h.2 ξ hξ))
        fun _ hx ht => hx.2 (hx.1.mpr ht)⟩
  intro h
  exact ⟨P.eventually_mono (P.eventually_and (h' τ) h.1) fun _ hx => hx.1.mpr hx.2,
    fun ξ hξ => P.eventually_mono (P.eventually_and (h' ξ) (h.2 ξ hξ))
      fun _ hx ht => hx.2 (hx.1.mp ht)⟩

end InfinitaryCombinatorics.PCF

/-!
# Same-law comparison for every admissible joint ultrafilter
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

theorem CutRowData.joint_upper (hr : CutRowData k μ G C)
    (hp : P.IsProper) (q : Point δ → Point δ) :
    HasTrueCofinality (frame (fun p => widthAssigned k R (pairOwner q p)) P) (length τ) ↔
      HasTrueCofinality (frame (widthAssigned k R) (P.pushforward (pairOwner q))) (length τ) := by
  let r (p : Point δ × ℕ) := (p.1,aboveSlot R p.2 p.1)
  have ha := rowArray_regular hr.aleph
  have hprog := rowArray_progressive hr.aleph hr.size
  exact (hr.system.readout_iff ha hprog hprog hp (r ∘ pairOwner q)).trans
    (hr.system.readout_iff ha hprog hprog (hp.pushforward (pairOwner q)) r).symm

theorem LowCutAssembly.joint_ultra (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C) (hk : K.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) (hp : P.IsUltrafilterDual)
    (hl : (K.fubini (innerCutLaw x)).Le (P.pushforward Prod.fst)) :
    HasTrueCofinality (frame (fun p => widthAssigned k R (pairOwner q p)) P) (length τ) ↔
    HasTrueCofinality (frame (jointLow v H q) P) (length τ) := by
  refine (hr.joint_upper hp.1 q).trans ?_
  by_cases h : ∃ M : Point δ → ℕ, P.Eventually fun p => p.2 ≤ M (q p.1)
  · obtain ⟨M,hm⟩ := h
    exact z.joint_width hr hk he hp.1 hl hm
  have hg (M : Point δ → ℕ) : P.Eventually fun p => M (q p.1) < p.2 :=
    P.eventually_mono ((hp.eventually_or_eventually_not
      (fun p => p.2 ≤ M (q p.1))).resolve_left fun hm => h ⟨M,hm⟩) fun _ h' => not_le.mp h'
  exact (hr.joint_escape_top hp.1 hg).trans (z.joint_escape hr hk he hp.1 hl hg)

end InfinitaryCombinatorics.PCF

/-!
# True cofinality on the same pair domain under arbitrary station-height couplings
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

/-- One fixed pair of tables, every genuine joint law extending the
station guard. The height need not be a function of the station; no
independence is required and neither law is required to be ultra. -/
theorem LowCutAssembly.joint_iff (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C) (hk : K.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) (hp : P.IsProper)
    (hl : (K.fubini (innerCutLaw x)).Le (P.pushforward Prod.fst)) :
    HasTrueCofinality (frame (fun p => widthAssigned k R (pairOwner q p)) P) (length τ) ↔
    HasTrueCofinality (frame (jointLow v H q) P) (length τ) := by
  have ha (p : Point δ × ℕ) : (widthAssigned k R (pairOwner q p)).IsRegular :=
    rowArray_regular hr.aleph (q p.1,aboveSlot R p.2 (q p.1))
  have hpa : P.Eventually fun p => #(Point δ × ℕ) < widthAssigned k R (pairOwner q p) :=
    P.eventually_of_forall fun p =>
      rowArray_progressive hr.aleph hr.size (q p.1,aboveSlot R p.2 (q p.1))
  have hb p := (z.joint_bounds p).1
  have hpb := z.joint_progressive hr he hl
  refine (tcf_iff_on_extensions ha hpa hp).trans
    (Iff.trans ?_ (tcf_iff_on_extensions hb hpb hp).symm)
  exact forall_congr' fun V => forall_congr' fun hv => forall_congr' fun hv' =>
    z.joint_ultra hr hk he hv (fun _ h' => hv' _ (hl _ h'))

theorem LowCutAssembly.joint_projected (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C) (hk : K.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) (hp : P.IsProper)
    (hl : (K.fubini (innerCutLaw x)).Le (P.pushforward Prod.fst)) :
    HasTrueCofinality (frame (widthAssigned k R) (P.pushforward (pairOwner q))) (length τ) ↔
    HasTrueCofinality (frame (jointLow v H q) P) (length τ) :=
  (hr.joint_upper hp q).symm.trans (z.joint_iff hr hk he hp hl)

end InfinitaryCombinatorics.PCF
