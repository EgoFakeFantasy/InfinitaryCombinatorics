import InfinitaryCombinatorics.PCF.Sh805.ClubScoreLaw
import InfinitaryCombinatorics.PCF.Sh805.ScheduleSupply

/-!
# Two-sided bounds on every local fixed-row score
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E S T : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {J Y : Type u} {r : Point δ → ℕ} {H : J → Point δ → ℕ}
  {D : Ideal Y} {e : Y → CutFiber P} {ν : J → Cardinal.{u}}
  {F B : J → Set (Point δ)} {z : J → Y → Cardinal.{u}} {s : ℕ → Y → Cardinal.{u}}
  {e' : Y → CutFiber (HighContact k E a)}

theorem ScheduledLift.high (t : ScheduledLift k V H F B e' D z s) (y : Y) :
    CutLaw E (e' y).site (e' y).law ∧ Order.cof (Iio (e' y).site) = ℵ₀ ∧
    omegaStep (omegaStep (k (e' y).site)) < s 0 y ∧
    ∀ m ≥ a, finStep (omegaStep (k (e' y).site)) (m+1) ≤ s (m+1) y ∧ s (m+1) y ≤ s 0 y := by
  obtain ⟨hc,ho,τ,hτ⟩ := (e' y).valid
  have hz : τ = s 0 y := unique_tcf (horizontalRow k 0) hτ.1 ((t.fixed 0).inner y)
  subst τ
  refine ⟨hc,ho,hτ.2.1,?_⟩
  intro m hm
  obtain ⟨θ,hθ,hv,hle⟩ := hτ.2.2 m hm
  have ht : θ = s (m+1) y := unique_tcf _ hv ((t.fixed (m+1)).inner y)
  exact ht ▸ And.intro hle hθ

end InfinitaryCombinatorics.PCF

/-!
# User of the lift may reselect a slot separately on each sampled law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E S T : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {J Y : Type u} {r : Point δ → ℕ} {H : J → Point δ → ℕ}
  {D : Ideal Y} {e : Y → CutFiber P} {ν : J → Cardinal.{u}}
  {F B : J → Set (Point δ)} {z : J → Y → Cardinal.{u}} {s : ℕ → Y → Cardinal.{u}}
  {e' : Y → CutFiber (HighContact k E a)}

/-- The section here is chosen after the sample. The right-hand product
is over these genuine laws, not over a previously fixed list of source schedules. -/
theorem ScheduledLift.reselect (t : ScheduledLift k V H F B e' D z s)
    (h : CutRowData k μ G C) (m : Y → ℕ) :
    HasTrueCofinality (frame (fun y => s (m y) y) D) (length τ) ↔
      HasTrueCofinality (frame (rowArray k)
        (D.fubini fun y => (e' y).law.pushforward (fun j => (j,m y)))) (length τ) := by
  let W (y : Y) := (e' y).law.pushforward (fun j => (j,m y))
  have hr := rowArray_regular h.aleph
  have hp (x : Point δ × ℕ) : δ < rowArray k x :=
    (h.large x.1).trans (base_lt_horizontalRow k x.2 x.1)
  have hw (y : Y) := ((t.high y).1.ultra).pushforward (fun j => (j,m y))
  have ht (y : Y) :
      HasTrueCofinality (frame (rowArray k) (W y)) (length (s (m y) y)) :=
    (readout_tcf_iff (fun j => (j,m y)) hr (fun x => (mk_ord_toType _).trans_lt (hp x))
      (t.high y).1.ultra _).mpr ((t.fixed (m y)).inner y)
  have hh (x) := t.small.trans_lt (hp x)
  exact ⟨fubini_tcf hr hh W hw ht t.ultra,
    labels_of_fubini_value hr hh hw ht t.ultra⟩

end InfinitaryCombinatorics.PCF

/-!
# Fix a source law and one owner marginal before the whole list of requests
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E S T : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {J Y : Type u} {r : Point δ → ℕ} {H : J → Point δ → ℕ}
  {D : Ideal Y} {e : Y → CutFiber P} {ν : J → Cardinal.{u}}
  {F B : J → Set (Point δ)} {z : J → Y → Cardinal.{u}} {s : ℕ → Y → Cardinal.{u}}
  {e' : Y → CutFiber (HighContact k E a)}

/-- The operator keeps a chosen compatible owner marginal exactly.
For the original source law only the requested events and products
(including all fixed rows) are asserted, not equality of all events. -/
theorem ClubReservoir.small_source (w : ClubReservoir E P)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (q : TracePlateau k μ G E d)
    (he : ∀ ξ < μ, ∃ i, ξ < k i) (hv : V.IsUltrafilterDual)
    (hs : ((pointNS hd h.uncountable).localize (· ∈ E)).Le V) :
    ∃ L : Ideal (Point δ), L.IsUltrafilterDual ∧ (pressureIdeal P hd h.uncountable).Le L ∧
      ∀ {J : Type u} (H : J → Point δ → ℕ), #J ≤ δ →
        ∀ F B : J → Set (Point δ), (∀ j, IsClub (F j)) → (∀ j, V.Eventually (· ∈ (B j))) →
        ∃ (Y : Type u) (e : Y → CutFiber P) (D : Ideal Y)
          (z : J → Y → Cardinal.{u}) (s : ℕ → Y → Cardinal.{u}),
          D.pushforward (CutFiber.site ∘ e) = L ∧ ScheduledLift k V H F B e D z s := by
  obtain ⟨K,hK,hl,hπ,hc⟩ := w.lift_source hd h.uncountable hv hs
  exact ⟨_,hK.pushforward CutFiber.site,hπ,
    fun {_} H hj _ _ hF hB => w.schedules_over h hd q he hv hs hK hl hc H hj hF hB⟩

end InfinitaryCombinatorics.PCF

/-!
# Readings indexed by a small alphabet over a possibly large family of inner laws
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X Z : Type u} {a : I → Cardinal.{u}} {b : Z → Cardinal.{u}}
  {W : X → Ideal I} {K P : Ideal X} {U : Ideal I} {L : Ideal Z} {π : X → Z}
  {τ σ : Cardinal.{u}}

structure LabelQuotient (a : I → Cardinal.{u}) (K : Ideal X) (W : X → Ideal I)
    (π : X → Z) (b : Z → Cardinal.{u}) : Prop where
  regular : ∀ i, (a i).IsRegular
  prog : ∀ i, #I < a i
  width : ∀ i, #Z < a i
  labels : ∀ z, (b z).IsRegular
  size : ∀ z, #Z < b z
  ultra : ∀ x, (W x).IsUltrafilterDual
  reads : K.Eventually fun x => HasTrueCofinality (frame a (W x)) (length (b (π x)))

theorem LabelQuotient.extend (q : LabelQuotient a K W π b) (h : K.Le P) :
    LabelQuotient a P W π b :=
  { q with reads := h _ q.reads }

theorem LabelQuotient.proper (q : LabelQuotient a K W π b) (h : K.IsProper) :
    (K.fubini W).IsProper :=
  fun hs => h.not_eventually_of_forall_not (P := fun x => (W x).Small (fun _ => True))
    (fun x => (q.ultra x).1) hs

end InfinitaryCombinatorics.PCF

/-!
# Read the true value on an actual section with this label law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X Z : Type u} {a : I → Cardinal.{u}} {b : Z → Cardinal.{u}}
  {W : X → Ideal I} {K P : Ideal X} {U : Ideal I} {L : Ideal Z} {π : X → Z}
  {τ σ : Cardinal.{u}}

theorem LabelQuotient.along (q : LabelQuotient a K W π b)
    (hK : K.IsUltrafilterDual) (f : LawSection (K.pushforward π) π)
    (he : (K.pushforward π).Eventually fun z =>
      HasTrueCofinality (frame a (W (f.val z))) (length (b (π (f.val z)))))
    (ht : HasTrueCofinality (frame b (K.pushforward π)) (length τ)) :
    HasTrueCofinality (frame a (((K.pushforward π).pushforward f.val).fubini W))
      (length τ) := by
  let L := K.pushforward π
  have hL := hK.pushforward π
  choose c hc hr using fun z => ultra_tcf_indexed q.regular (q.ultra (f.val z))
  have ht' : HasTrueCofinality (frame c L) (length τ) := by
    apply tcf_of_eventual_eq q.labels hc hL.1 (true_length_regular q.labels hL.1 ht) _ ht
    refine L.eventually_mono (L.eventually_and he f.property) ?_
    intro z hz
    exact (congrArg b hz.2).symm.trans (unique_tcf _ hz.1 (hr z))
  exact fubini_tcf q.regular q.width (fun z => W (f.val z))
    (fun z => q.ultra (f.val z)) hr hL ht'

end InfinitaryCombinatorics.PCF

/-!
# No width bound on the full outer ultrafilter
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X Z : Type u} {a : I → Cardinal.{u}} {b : Z → Cardinal.{u}}
  {W : X → Ideal I} {K P : Ideal X} {U : Ideal I} {L : Ideal Z} {π : X → Z}
  {τ σ : Cardinal.{u}}

theorem LabelQuotient.sum_of_label (q : LabelQuotient a K W π b)
    (hK : K.IsUltrafilterDual) (ht : HasTrueCofinality (frame b (K.pushforward π)) (length τ)) :
    HasTrueCofinality (frame a (K.fubini W)) (length τ) := by
  obtain ⟨B,hB⟩ := jech_9_5 q.regular q.prog
  obtain ⟨M,hM,hm⟩ := LawSection.lift hK π
  let L := K.pushforward π
  let F (f : LawSection L π) := L.pushforward f.val
  have hread : (M.fubini F).Eventually (fun x =>
      HasTrueCofinality (frame a (W x)) (length (b (π x)))) := by
    rw [show M.fubini F = K from hm]
    exact q.reads
  rw [← hm]
  exact hB.tcf_sum_of_eventually (V := fun f => (F f).fubini W) q.regular q.prog hM
    (fun f => ((hK.pushforward π).pushforward f.val).fubini W q.ultra)
    (M.eventually_mono ((Ideal.fubini_eventually_iff M F _).mp hread)
      fun f hf => q.along hK f hf ht)

theorem LabelQuotient.ultra_iff (q : LabelQuotient a K W π b) (hK : K.IsUltrafilterDual) :
    HasTrueCofinality (frame a (K.fubini W)) (length τ) ↔
      HasTrueCofinality (frame b (K.pushforward π)) (length τ) := by
  obtain ⟨ν,_,hn⟩ := ultra_tcf_indexed q.labels (hK.pushforward π)
  exact ⟨fun ht => unique_tcf _ (q.sum_of_label hK hn) ht ▸ hn,q.sum_of_label hK⟩

end InfinitaryCombinatorics.PCF

/-!
# Lift an arbitrary ultrafilter extension through a small projection
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X Z : Type u} {a : I → Cardinal.{u}} {b : Z → Cardinal.{u}}
  {W : X → Ideal I} {K P : Ideal X} {U : Ideal I} {L : Ideal Z} {π : X → Z}
  {τ σ : Cardinal.{u}}

theorem sum_of_points (K : Ideal X) (π : X → Z) :
    (K.fubini fun x => Ideal.excludePoint (π x)) = K.pushforward π := by
  refine Ideal.ext fun _ => ⟨?_,?_⟩
  · intro h
    exact K.subset_small h fun _ hi hn => hn hi
  intro h
  exact K.subset_small h fun _ hi => not_not.mp hi

theorem projection_lift (hL : L.IsUltrafilterDual) (he : (K.pushforward π).Le L) :
    ∃ P : Ideal X, P.IsUltrafilterDual ∧ K.Le P ∧ P.pushforward π = L := by
  let F (x : X) := Ideal.excludePoint (π x)
  have hf : (K.fubini F).Le L := by
    rw [show K.fubini F = K.pushforward π from sum_of_points _ _]
    exact he
  obtain ⟨P,hP,hl,hp⟩ := sumDemand.lift (fun x => Ideal.excludePoint_isUltrafilterDual (π x)) hL hf
  exact ⟨P,hP,hl,(sum_of_points P π).symm.trans hp⟩

theorem fubini_above (hl : K.Le P) (W : X → Ideal I) : (K.fubini W).Le (P.fubini W) :=
  fun _ hs => hl _ hs

end InfinitaryCombinatorics.PCF

/-!
# Reflect true cofinality itself for every proper strengthening
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X Z : Type u} {a : I → Cardinal.{u}} {b : Z → Cardinal.{u}}
  {W : X → Ideal I} {K P : Ideal X} {U : Ideal I} {L : Ideal Z} {π : X → Z}
  {τ σ : Cardinal.{u}}

theorem LabelQuotient.proper_iff (q : LabelQuotient a K W π b) (hK : K.IsProper) :
    HasTrueCofinality (frame a (K.fubini W)) (length τ) ↔
      HasTrueCofinality (frame b (K.pushforward π)) (length τ) := by
  rw [tcf_iff_on_extensions q.regular ((K.fubini W).eventually_of_forall q.prog) (q.proper hK),
    tcf_iff_on_extensions q.labels ((K.pushforward π).eventually_of_forall q.size)
      (hK.pushforward π)]
  constructor
  · intro ht L hL he
    obtain ⟨P,hP,hl,rfl⟩ := projection_lift hL he
    exact ((q.extend hl).ultra_iff hP).mp
      (ht _ (hP.fubini W q.ultra) (fubini_above hl W))
  intro ht U hU he
  obtain ⟨P,hP,hl,rfl⟩ := sumDemand.lift q.ultra hU he
  exact ((q.extend hl).ultra_iff hP).mpr
    (ht _ (hP.pushforward π) (Ideal.pushforward_mono hl π))

theorem LabelQuotient.local_iff (q : LabelQuotient a K W π b)
    (T : X → Prop) (ht : ¬ K.Small T) :
    HasTrueCofinality (frame a ((K.localize T).fubini W)) (length τ) ↔
      HasTrueCofinality (frame b ((K.localize T).pushforward π)) (length τ) :=
  (q.extend (K.le_localize T)).proper_iff (by simpa using ht)

end InfinitaryCombinatorics.PCF

/-!
# The complete ultrafilter spectrum and all relative rank thresholds
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X Z : Type u} {a : I → Cardinal.{u}} {b : Z → Cardinal.{u}}
  {W : X → Ideal I} {K P : Ideal X} {U : Ideal I} {L : Ideal Z} {π : X → Z}
  {τ σ : Cardinal.{u}}

def ReadingSet (a : I → Cardinal.{u}) (K : Ideal I) : Set Cardinal.{u} :=
  {ν | ∃ U : Ideal I, U.IsUltrafilterDual ∧ K.Le U ∧ HasTrueCofinality (frame a U) (length ν)}

theorem LabelQuotient.spectrum (q : LabelQuotient a K W π b) :
    ReadingSet a (K.fubini W) = ReadingSet b (K.pushforward π) := by
  ext ν
  constructor
  · rintro ⟨U,hU,he,ht⟩
    obtain ⟨P,hP,hl,rfl⟩ := sumDemand.lift q.ultra hU he
    exact ⟨_,hP.pushforward π,Ideal.pushforward_mono hl π,((q.extend hl).ultra_iff hP).mp ht⟩
  rintro ⟨L,hL,he,ht⟩
  obtain ⟨P,hP,hl,rfl⟩ := projection_lift hL he
  exact ⟨_,hP.fubini W q.ultra,fubini_above hl W,((q.extend hl).ultra_iff hP).mpr ht⟩

theorem LabelQuotient.at_slice (q : LabelQuotient a K W π b) (T : X → Prop) :
    ReadingSet a ((K.localize T).fubini W) = ReadingSet b ((K.localize T).pushforward π) :=
  (q.extend (K.le_localize T)).spectrum

theorem LabelQuotient.below (q : LabelQuotient a K W π b) (T : X → Prop) (σ : Cardinal.{u}) :
    ReadingSet a ((K.localize T).fubini W) ⊆ Iio σ ↔
      ReadingSet b ((K.localize T).pushforward π) ⊆ Iio σ := by
  rw [q.at_slice T]

end InfinitaryCombinatorics.PCF

/-!
# Uniform upper bounds pass to the actual inner laws on a large set
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X Z : Type u} {a : I → Cardinal.{u}} {b : Z → Cardinal.{u}}
  {W : X → Ideal I} {K P : Ideal X} {U : Ideal I} {L : Ideal Z} {π : X → Z}
  {τ σ : Cardinal.{u}}

theorem inner_upper (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hu : ∀ x, (W x).IsUltrafilterDual) (h : ReadingSet a (K.fubini W) ⊆ Iic σ) :
    K.Eventually fun x => ∀ ν : Cardinal.{u}, HasTrueCofinality (frame a (W x)) (length ν) →
      ν ≤ σ := by
  apply (Ideal.eventually_iff_forall_ultrafilterDual_extension _ _).mpr
  intro P hP hl
  obtain ⟨ν,_,ht⟩ := ultra_tcf_indexed hr (hP.fubini W hu)
  have hn : ν ≤ σ := h ⟨_,hP.fubini W hu,fubini_above hl W,ht⟩
  exact P.eventually_mono (inner_le_sum_reading hr hp hu hP ht) fun _ hx _ hv =>
    (hx _ hv).trans hn

end InfinitaryCombinatorics.PCF

/-!
# All true readings of a positive row on the prescribed source ideal
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}

theorem CutRowData.source_band (h : CutRowData k μ G C)
    (hd : δ.IsRegular) (hc : ∀ ξ < μ, ∃ i, ξ < k i)
    (hν : τ ∈ ReadingSet (horizontalRow k (n+1)) ((pointNS hd h.uncountable).localize (· ∈ E))) :
    μ < τ ∧ ∃ m ≤ n, τ = finStep μ (m+1) := by
  obtain ⟨V,hV,hs,ht⟩ := hν
  choose f _ hh using fun m => (h.reading m).realize hV
  have hE : V.Eventually (· ∈ E) := hs _ ⟨_,IsClub.univ,fun _ _ h' => h'.1 h'.2⟩
  have hv : GlobalScoreLaw k E V f :=
    ⟨hV,hE,fun _ hD => hs _ ⟨_,hD,fun _ hj h' => h'.1 hj⟩,hh⟩
  exact unique_tcf _ (hh (n+1)) ht ▸
    And.intro (hv.above h h.singular hc (n+1)) (hv.finite h hd h.singular hc n)

theorem ClubReservoir.row_upper (w : ClubReservoir E P) (h : CutRowData k μ G C)
    (hd : δ.IsRegular) (hc : ∀ ξ < μ, ∃ i, ξ < k i) (n : ℕ) :
    (cutFiberIdeal P hd h.uncountable).Eventually fun x =>
      ∀ ν : Cardinal.{u}, HasTrueCofinality (frame (horizontalRow k (n+1)) x.law) (length ν) →
        ν ≤ finStep μ (n+1) := by
  have hr := h.reading (n+1)
  refine inner_upper (W := CutFiber.law) hr.regular hr.prog
    (fun x => (x.cut w.toClubPressure).ultra) ?_
  rw [w.law hd h.uncountable]
  intro ν hn
  obtain ⟨m,hm,rfl⟩ := (h.source_band hd hc hn).2
  exact (finStep_strictMono μ).monotone (Nat.succ_le_succ hm)

end InfinitaryCombinatorics.PCF

/-!
# Common alphabet of actual positive row addresses and top finite labels
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}

abbrev AddressBook (δ : Cardinal.{u}) := (Point δ × ℕ) ⊕ ULift.{u} ℕ

noncomputable section

def addressValue (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u}) :
    AddressBook δ → Cardinal.{u} :=
  Sum.elim (fun t => finStep (k t.1) (t.2+1)) (fun r => finStep μ (r.down+1))

end

theorem CutRowData.book_size (h : CutRowData k μ G C) :
    #(AddressBook δ) ≤ δ := by
  simp only [AddressBook,mk_sum,mk_uLift,mk_nat,lift_aleph0,lift_id]
  exact (add_le_add h.pair_small h.uncountable.le).trans_eq (add_eq_self h.uncountable.le)

theorem CutRowData.book_regular (h : CutRowData k μ G C) (z : AddressBook δ) :
    (addressValue k μ z).IsRegular := by
  rcases z with t|r
  · exact finStep_regular (h.aleph t.1) t.2
  exact finStep_regular h.singular.aleph0_le r.down

theorem CutRowData.book_large (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (z : AddressBook δ) : δ < addressValue k μ z := by
  rcases z with t|r
  · exact (h.large t.1).trans (lt_finStep_succ _ _)
  let i := (point_nonempty hd).some
  exact ((h.large i).trans (h.below i)).trans (lt_finStep_succ _ _)

end InfinitaryCombinatorics.PCF

/-!
# Each active score is a real address or a specified top label
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}

def RowAddress (n : ℕ) (z : AddressBook δ) : Prop :=
  (∃ j, z = .inl (j,n)) ∨ ∃ r ≤ n, z = .inr (ULift.up r)

theorem TracePlateau.address (q : TracePlateau k μ G E d) (h : CutRowData k μ G C)
    (hc : V.IsUltrafilterDual) (he : V.Eventually (· ∈ E))
    (ht : HasTrueCofinality (frame (horizontalRow k (n+1)) V) (length τ))
    (hu : τ ≤ finStep μ (n+1)) :
    ∃ z : AddressBook δ, RowAddress n z ∧ addressValue k μ z = τ := by
  rcases lt_or_ge τ μ with hl|hl
  · obtain ⟨j,hj⟩ := q.rows n τ hl ⟨V,hc,fun h' =>
      (hc.small_iff_not_eventually _).mp h' he,ht⟩
    exact ⟨.inl (j,n),Or.inl ⟨j,rfl⟩,hj⟩
  have hr := true_length_regular (h.reading (n+1)).regular hc.1 ht
  have hh : μ < τ := lt_of_le_of_ne hl fun eq => h.singular.not_isRegular (eq.symm ▸ hr)
  obtain ⟨r,hr⟩ := mem_finStep_interval hh hu
  exact ⟨.inr (ULift.up r.val),Or.inr ⟨r.val,Nat.le_of_lt_succ r.isLt,rfl⟩,hr.symm⟩

end InfinitaryCombinatorics.PCF

/-!
# Countably many tests on a fiber ideal use a single club
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}

theorem cutFiberIdeal.list (P : Point δ → Set (Ideal (Point δ))) (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) (R : ℕ → CutFiber P → Prop)
    (hr : ∀ n, (cutFiberIdeal P hd hu).Eventually (R n)) :
    ∃ D : Set (Point δ), IsClub D ∧ ∀ x ∈ fiberRegion P D, ∀ n, R n x := by
  have hs (n : ℕ) : ∃ D, IsClub D ∧ ∀ x ∈ fiberRegion P D, ¬¬ R n x := hr n
  choose D hD hR using hs
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  refine ⟨_,IsClub.iInter (hco.trans_ne hu.ne') hω hD,fun x hx n => ?_⟩
  exact not_not.mp (hR n x (fiberRegion.mono (iInter_subset D n) hx))

end InfinitaryCombinatorics.PCF

/-!
# One table works for all heights and all laws meeting one club
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}

def AddressTable (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (D : Set (Point δ)) (p : CutFiber P → ℕ → AddressBook δ) : Prop :=
  ∀ x ∈ fiberRegion P D, ∀ n, RowAddress n (p x n) ∧
    HasTrueCofinality (frame (horizontalRow k (n+1)) x.law) (length (addressValue k μ (p x n)))

theorem ClubReservoir.address_table (w : ClubReservoir E P)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (hc : ∀ ξ < μ, ∃ i, ξ < k i)
    (q : TracePlateau k μ G E d) :
    ∃ (D : Set (Point δ)) (p : CutFiber P → ℕ → AddressBook δ),
      IsClub D ∧ AddressTable k μ D p := by
  classical
  obtain ⟨D,hD,hall⟩ := cutFiberIdeal.list P hd h.uncountable _ (w.row_upper h hd hc)
  have hs (x : CutFiber P) (n : ℕ) :
      ∃ z : AddressBook δ, x ∈ fiberRegion P D → RowAddress n z ∧
        HasTrueCofinality (frame (horizontalRow k (n+1)) x.law) (length (addressValue k μ z)) := by
    by_cases hx : x ∈ fiberRegion P D
    · have hx' := x.cut w.toClubPressure
      obtain ⟨τ,_,ht⟩ := (h.reading (n+1)).realize hx'.ultra
      obtain ⟨z,hz,hv⟩ := q.address h hx'.ultra
        (x.law.eventually_mono hx'.sites (fun _ hi => hi.1)) ht (hall x hx n _ ht)
      exact ⟨z,fun _ => ⟨hz,hv.symm ▸ ht⟩⟩
    exact ⟨.inr (ULift.up 0),fun h' => (hx h').elim⟩
  choose p hp using hs
  exact ⟨D,p,hD,fun x hx n => hp x n hx⟩

end InfinitaryCombinatorics.PCF

/-!
# The receiving base of a late local reading is beyond the whole finite block
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

theorem AddressTable.late (q : AddressTable k μ D p') (h : CutRowData k μ G C)
    {x : CutFiber (HighContact k E a)} (hx : x ∈ fiberRegion (HighContact k E a) D)
    (n : ℕ) (hn : a ≤ n) :
    (∃ j, p' x n = .inl (j,n) ∧ x.site < j ∧ omegaStep (k x.site) ≤ k j) ∨
      ∃ r ≤ n, p' x n = .inr (ULift.up r) := by
  obtain ⟨hr,ht⟩ := q x hx n
  rcases hr with ⟨j,hj⟩ | hr
  · left
    obtain ⟨_,_,τ,hτ⟩ := x.valid
    obtain ⟨ν,_,hu,hl⟩ := hτ.2.2 n hn
    have hh : finStep (omegaStep (k x.site)) (n+1) ≤ addressValue k μ (p' x n) :=
      hl.trans_eq (unique_tcf _ hu ht)
    rw [hj] at hh
    have hb : omegaStep (k x.site) ≤ k j := (finStep_strictMono_base (n+1)).le_iff_le.mp hh
    exact ⟨j,hj,h.strict.lt_iff_lt.mp ((lt_omegaStep _).trans_le hb),hb⟩
  exact Or.inr hr

end InfinitaryCombinatorics.PCF

/-!
# A single positive row, with the source on its original domain
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

theorem AddressTable.fixed (q : AddressTable k μ D p) (hD : IsClub D)
    (w : ClubPressure E P) (h : CutRowData k μ G C) (hd : δ.IsRegular) (n : ℕ) :
    LabelQuotient (horizontalRow k (n+1)) (cutFiberIdeal P hd h.uncountable) CutFiber.law
      (fun x => p x n) (addressValue k μ) := by
  have hr := h.reading (n+1)
  exact ⟨hr.regular,hr.prog,
    fun i => h.book_size.trans_lt ((h.large i).trans (lt_finStep_succ _ _)),
    h.book_regular,fun z => h.book_size.trans_lt (h.book_large hd z),
    fun x => (x.cut w).ultra,⟨D,hD,fun x hx hn => hn (q x hx n).2⟩⟩

end InfinitaryCombinatorics.PCF

/-!
# Post-selected positive rows on a common input index
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

def selectedRowLaw (m : CutFiber P → ℕ) (x : CutFiber P) : Ideal (Point δ × ℕ) :=
  x.law.pushforward (fun j => (j,m x + 1))

theorem AddressTable.moving (q : AddressTable k μ D p) (hD : IsClub D)
    (w : ClubPressure E P) (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (m : CutFiber P → ℕ) :
    LabelQuotient (rowArray k) (cutFiberIdeal P hd h.uncountable) (selectedRowLaw m)
      (fun x => p x (m x)) (addressValue k μ) := by
  have hr := rowArray_regular h.aleph
  have hp (t : Point δ × ℕ) : δ < rowArray k t :=
    (h.large t.1).trans (base_lt_horizontalRow k t.2 t.1)
  refine ⟨hr,fun t => h.pair_small.trans_lt (hp t),fun t => h.book_size.trans_lt (hp t),
    h.book_regular,fun z => h.book_size.trans_lt (h.book_large hd z),
    fun x => (x.cut w).ultra.pushforward _,⟨D,hD,?_⟩⟩
  intro x hx hn
  apply hn
  exact (readout_tcf_iff (fun j => (j,m x + 1)) hr
    (fun t => (mk_ord_toType _).trans_lt (hp t)) (x.cut w).ultra _).mpr (q x hx (m x)).2

end InfinitaryCombinatorics.PCF

/-!
# A full law on a set of witnesses reads exactly the PCF of its label image
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X Z : Type u} {a : I → Cardinal.{u}} {b : Z → Cardinal.{u}}
  {W : X → Ideal I} {K P : Ideal X} {U : Ideal I} {L : Ideal Z} {π : X → Z}
  {τ σ : Cardinal.{u}}

theorem empty_image_iff (π : X → Z) (b : Z → Cardinal.{u}) :
    τ ∈ ReadingSet b ((Ideal.emptyOnly X).pushforward π) ↔ OnSupport b (range π) τ := by
  constructor
  · rintro ⟨L,hL,hl,ht⟩
    have he : L.Eventually (· ∈ (range π)) := hl _ (fun x hx => hx (mem_range_self x))
    exact ⟨L,hL,fun hs => (hL.small_iff_not_eventually _).mp hs he,ht⟩
  rintro ⟨L,hL,hs,ht⟩
  have he : L.Eventually (· ∈ (range π)) := (hL.small_or_compl_small _).resolve_left hs
  refine ⟨L,hL,fun _ hh => L.subset_small he ?_,ht⟩
  rintro _ hx ⟨x,rfl⟩
  exact hh x hx

theorem uniform_image (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hw : ∀ i, #Z < a i) (hb : ∀ z, (b z).IsRegular) (hz : ∀ z, #Z < b z)
    (hu : ∀ x, (W x).IsUltrafilterDual) (ht : ∀ x, HasTrueCofinality
      (frame a (W x)) (length (b (π x)))) :
    τ ∈ ReadingSet a ((Ideal.emptyOnly X).fubini W) ↔ OnSupport b (range π) τ := by
  have q : LabelQuotient a (Ideal.emptyOnly X) W π b :=
    ⟨hr,hp,hw,hb,hz,hu,(Ideal.emptyOnly X).eventually_of_forall ht⟩
  rw [q.spectrum]
  exact empty_image_iff π b

end InfinitaryCombinatorics.PCF

/-!
# Inner laws can be replaced on a null set of sites
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X Z : Type u} {a : I → Cardinal.{u}} {b : Z → Cardinal.{u}}
  {W : X → Ideal I} {K P : Ideal X} {U : Ideal I} {L : Ideal Z} {π : X → Z}
  {τ σ : Cardinal.{u}}

theorem fubini_ae_congr {W' : X → Ideal I} (he : K.Eventually fun x => W x = W' x) :
    K.fubini W = K.fubini W' := by
  refine Ideal.ext fun S => ?_
  change (K.Eventually fun x => (W x).Small S) ↔ (K.Eventually fun x => (W' x).Small S)
  exact ⟨fun h => K.eventually_mono (K.eventually_and h he) fun _ hx => hx.2 ▸ hx.1,
    fun h => K.eventually_mono (K.eventually_and h he) fun _ hx => hx.2.symm ▸ hx.1⟩

def FixedHeightLaw (K : Ideal X) (m : X → ℕ) : Set (Ideal X) :=
  {P | P.IsUltrafilterDual ∧ K.Le P ∧ ∃ n, P.Eventually (fun x => m x = n)}

theorem fixedHeight_pos {m : X → ℕ} {n : ℕ} {S : X → Prop}
    (h : ¬ K.Small (fun x => S x ∧ m x = n)) :
    ∃ P ∈ FixedHeightLaw K m, P.Eventually S := by
  let T (x : X) := S x ∧ m x = n
  have hh : (K.localize T).IsProper := (Ideal.localize_isProper_iff K T).mpr h
  obtain ⟨P,hP,hp⟩ := exists_ultrafilterDual_ideal_extending _ hh
  have he : P.Eventually T := hp _ (K.subset_small K.empty_small fun _ u => u.1 u.2)
  exact ⟨P,⟨hP,Ideal.le_trans (K.le_localize T) hp,n,
    P.eventually_mono he fun _ ht => ht.2⟩,P.eventually_mono he fun _ ht => ht.1⟩

end InfinitaryCombinatorics.PCF

/-!
# The full intersection of the fixed-height laws on the outer fiber domain
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}

theorem cutFiberIdeal.by_height (P : Point δ → Set (Ideal (Point δ)))
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (m : CutFiber P → ℕ) :
    let K₀ := cutFiberIdeal P hd hu
    (Ideal.emptyOnly (FixedHeightLaw K₀ m)).fubini Subtype.val = K₀ := by
  intro K₀
  refine Ideal.ext fun S => ?_
  constructor
  · intro hl
    have hh (n : ℕ) : K₀.Small (fun x => S x ∧ m x = n) := by
      by_contra hn
      obtain ⟨U,hU,he⟩ := fixedHeight_pos hn
      exact (hU.1.small_iff_not_eventually S).mp (not_not.mp (hl ⟨U,hU⟩)) he
    have ht (n : ℕ) : K₀.Eventually (fun x => ¬ (S x ∧ m x = n)) :=
      K₀.subset_small (hh n) (fun _ hx => not_not.mp hx)
    obtain ⟨D,hD,h⟩ := cutFiberIdeal.list P hd hu _ ht
    exact ⟨D,hD,fun x hx hs => h x hx (m x) ⟨hs,rfl⟩⟩
  intro hs
  exact (Ideal.emptyOnly _).eventually_of_forall fun U => U.property.2.1 _ hs

end InfinitaryCombinatorics.PCF
