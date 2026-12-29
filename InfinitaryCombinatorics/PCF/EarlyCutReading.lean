import InfinitaryCombinatorics.PCF.SimultaneousCountableCuts
import InfinitaryCombinatorics.Principles.ShelahGuessing.Indexing

/-!
# Early indices for simultaneous PCF readings

For each domain of size at most ℵ₁ we first select strictly fewer than ν
sections. The support to be read may vary and only its own spectrum has
to lie strictly below ν. A single bound works for any later collection
of domains smaller than every factor.

At regular ν, an enumeration and one club make every reading of an
earlier domain available before the cut. This schedules sections, without
assuming an enumeration of all countable subsets of initial segments.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set
universe u

variable {I : Type u} {a : I → Cardinal.{u}} {ν : Cardinal.{u}}

/-- The strict part of the spectrum is bounded strictly below ν.
The label ν itself, if present, is deliberately excluded. -/
theorem QuietThrough.countable_spectrum_bound (h : QuietThrough ν) (cf : ℵ₀ < ν.ord.cof)
    (size : #I ≤ ℵ₀) (hr : ∀ i, (a i).IsRegular) (big : ∀ i, ℵ₁ < a i) :
    sSup {τ | Possible a τ ∧ τ < ν} < ν := by
  have few : {τ | Possible a τ ∧ τ < ν}.Countable :=
    by
      apply (h.spectrum size hr big).mono
      exact fun _ m => ⟨m.1,m.2.le⟩
  refine sSup_lt_of_lt_cof_ord (s := {τ | Possible a τ ∧ τ < ν}) ?_ (fun _ m => m.2)
  rw [← Cardinal.lift_ord,← Ordinal.lift_cof]
  exact few.le_aleph0.trans_lt (aleph0_lt_lift.mpr cf)

/-- A countable product needs only the inclusive reading theorem at one
smaller cardinal, chosen before the support. -/
theorem QuietThrough.strict_countable_cut_reading (h : QuietThrough ν)
    (high : ℵ₁ < ν) (cf : ℵ₀ < ν.ord.cof) (size : #I ≤ ℵ₀)
    (hr : ∀ i, (a i).IsRegular) (big : ∀ i, ℵ₁ < a i) :
    ∃ (V : Set (Section a)) (F : Section a → Section a), #V < ν ∧
      ∀ (r : Point (ℵ₁ : Cardinal.{u}) → Section a) (c : Section a),
        (∀ i, ContinuousCut (fun t => r t i) (c i)) →
        (∀ t i, F (r t) i < c i) →
        ∀ S : Set I, (∀ τ, OnSupport a S τ → τ < ν) →
          ∃ W ⊆ V, W.Finite ∧ ∀ i ∈ S, ∃ w ∈ W, w i = c i := by
  let L := {τ | Possible a τ ∧ τ < ν}
  let κ := max ℵ₁ (sSup L)
  have lt : κ < ν := max_lt high (h.countable_spectrum_bound cf size hr big)
  have few : {τ | Possible a τ ∧ τ ≤ κ}.Countable :=
    by
      apply (h.spectrum size hr big).mono
      exact fun _ m => ⟨m.1,m.2.trans lt.le⟩
  obtain ⟨V,F,num,read⟩ := countable_cut_reading (κ := κ) (le_max_left _ _) size hr big few
  refine ⟨V,F,num.trans_lt lt,fun r c cut closed S bound => read r c cut closed S ?_⟩
  intro τ supp
  have low := bound τ supp
  obtain ⟨U,ul,_,ht⟩ := supp
  obtain ⟨ρ,reg,tcf⟩ := ultra_tcf_indexed hr ul
  have poss : Possible a τ := ⟨(unique_tcf a tcf ht) ▸ reg,U,ul,ht⟩
  exact (le_csSup (show BddAbove L from ⟨ν,fun _ m => m.2.le⟩)
    (show τ ∈ L from ⟨poss,low⟩)).trans (le_max_right _ _)

/-- Request an operation only on T, and extend its output to the ambient
product so that operations on overlapping domains can be bounded together. -/
private theorem request_on_countable (h : QuietThrough ν)
    (high : ℵ₁ < ν) (cf : ℵ₀ < ν.ord.cof)
    (hr : ∀ i, (a i).IsRegular) (big : ∀ i, ℵ₁ < a i)
    {T : Set I} (cnt : T.Countable) :
    ∃ (V : Set (Section a)) (F : Section a → Section a), #V < ν ∧
      ∀ (r : Point (ℵ₁ : Cardinal.{u}) → Section a) (c : Section a),
        (∀ i, ContinuousCut (fun t => r t i) (c i)) →
        (∀ t i, F (r t) i < c i) →
        ∀ S ⊆ T, (∀ τ, OnSupport a S τ → τ < ν) →
          ∃ W ⊆ V, W.Finite ∧ ∀ i ∈ S, ∃ w ∈ W, w i = c i := by
  classical
  let b (j : T) := a j.val
  obtain ⟨V,F,num,read⟩ := h.strict_countable_cut_reading (a := b) high cf cnt.le_aleph0
    (fun j => hr j.val) (fun j => big j.val)
  let res (v : Section a) : Section b := fun j => v j.val
  let pad (v : Section b) : Section a := fun i =>
    if hi : i ∈ T then v ⟨i,hi⟩ else Ordinal.ToType.mk ⟨0,(hr i).ord_pos⟩
  have inside (v : Section b) (i : I) (hi : i ∈ T) : pad v i = v ⟨i,hi⟩ := dite_eq_left hi
  refine ⟨pad '' V,pad ∘ F ∘ res,mk_image_le.trans_lt num,?_⟩
  intro r c cut closed S sub bound
  let P : Set T := Subtype.val ⁻¹' S
  have localBound (τ) (ht : OnSupport b P τ) : τ < ν := by
    apply bound τ
    have thin : #P ≤ ℵ₀ := (mk_set_le P).trans cnt.le_aleph0
    have ht' := (onSupport_image_local (Subtype.val : T → I) hr P (fun j _ =>
      thin.trans_lt (aleph0_lt_aleph_one.trans (big j.val)))).mpr ht
    exact ht'.mono (image_preimage_subset _ _)
  have cl (t) (j : T) : F (res (r t)) j < res c j :=
    (inside (F (res (r t))) j.val j.property).symm.trans_lt (closed t j.val)
  obtain ⟨W,subV,fin,hit⟩ := read (res ∘ r) (res c) (fun j => cut j.val) cl P localBound
  refine ⟨pad '' W,image_mono subV,fin.image pad,fun i hi => ?_⟩
  obtain ⟨v,hv,eq⟩ := hit ⟨i,sub hi⟩ hi
  exact ⟨pad v,mem_image_of_mem pad hv,(inside v i (sub hi)).trans eq⟩

/-- The list for each domain is short even when the whole product is
large. Only the domains requested together must be fewer than each factor.
In particular the number of requests can exceed ℵ₁. -/
theorem QuietThrough.strict_simultaneous_reading (h : QuietThrough ν) (cf : ℵ₁ < ν.ord.cof)
    (hr : ∀ i, (a i).IsRegular) (big : ∀ i, ℵ₁ < a i) :
    ∃ V : Set I → Set (Section a), (∀ Q, #(V Q) < ν) ∧
      ∀ B : Set (Set I), (∀ i, #B < a i) → (∀ Q ∈ B, #Q ≤ ℵ₁) →
      ∀ seed : Section a, ∃ c : Section a, (∀ i, seed i < c i) ∧
      ∀ Q ∈ B, ∀ S ⊆ Q, S.Countable → (∀ τ, OnSupport a S τ → τ < ν) →
        ∃ W ⊆ V Q, W.Finite ∧ ∀ i ∈ S, ∃ w ∈ W, w i = c i := by
  have high := cf.trans_le (Ordinal.cof_ord_le ν)
  have rows (Q : Set I) : ∃ T : Set (Set I), #T ≤ ℵ₁ ∧ (∀ t ∈ T, t.Countable) ∧
      (#Q ≤ ℵ₁ → ∀ S ⊆ Q, S.Countable → ∃ t ∈ T, S ⊆ t) := by
    by_cases small : #Q ≤ ℵ₁
    · obtain ⟨T,sub,num,cover⟩ := small_countable_rows small
      exact ⟨T,num,fun _ ht => (sub ht).1,fun _ S hs cnt => cover S ⟨cnt,hs⟩⟩
    exact ⟨∅,by simp,by simp,fun bad => (small bad).elim⟩
  choose T card count cover using rows
  choose V F num read using fun (Q : Set I) (t : T Q) =>
    request_on_countable h high (aleph0_lt_aleph_one.trans cf) hr big (count Q t.val t.property)
  have short (Q : Set I) : #(⋃ t, V Q t) < ν :=
    mk_iUnion_le_sum_mk.trans_lt ((sum_le_mk_mul_iSup _).trans_lt
      (mul_lt_of_lt (aleph0_lt_aleph_one.trans high).le ((card Q).trans_lt high)
        (iSup_lt_of_lt_cof_ord ((card Q).trans_lt cf) (num Q))))
  refine ⟨fun Q => ⋃ t, V Q t,short,?_⟩
  intro B width small seed
  -- First bound the countable rows of one domain, then the actual domains.
  choose G dominates using fun (Q : Set I) (v : Section a) =>
    section_bound hr (fun i => (card Q).trans_lt (big i)) (fun t : T Q => F Q t v)
  choose H top using fun v : Section a =>
    section_bound hr width (fun j : B => G j.val v)
  let := Cardinal.noMaxOrder (isRegular_aleph_one.{u}).aleph0_le
  obtain ⟨r,c,cut,step⟩ := continuous_history hr isRegular_aleph_one big
    (fun _ _ v i => max (seed i) (H v i))
  have low (t) (i) : max (seed i) (H (r t) i) < c i := by
    obtain ⟨z,hz⟩ := exists_gt t
    exact (step t z hz i).trans ((cut i).lt z)
  obtain ⟨t₀⟩ := point_nonempty (isRegular_aleph_one.{u})
  refine ⟨c,fun i => (le_max_left _ _).trans_lt (low t₀ i),?_⟩
  intro Q hQ S sub cnt bound
  obtain ⟨t,ht,inc⟩ := cover Q (small Q hQ) S sub cnt
  let j : T Q := ⟨t,ht⟩
  have closed (z) (i) : F Q j (r z) i < c i :=
    (dominates Q (r z) j i).trans ((top (r z) ⟨Q,hQ⟩ i).trans
      ((le_max_right _ _).trans_lt (low z i)))
  obtain ⟨W,inV,fin,hit⟩ := read Q j r c cut closed S inc bound
  exact ⟨W,inV.trans (subset_iUnion (V Q) j),fin,hit⟩

/-- Given an arbitrary list of domains, one enumeration of sections and
one club work before the requests and lower bounds are chosen. For each
request the same c works at every later cut in the club. No regularity
of the cut and no bound on the full spectrum of a domain are needed. -/
theorem early_cut_reading (reg : ν.IsRegular) (high : ℵ₁ < ν)
    (quiet : ∀ L < ν, L.IsSingular → L.ord.cof = ℵ₁ → ¬ IsStationary (highCountablePp L))
    (hr : ∀ i, (a i).IsRegular) (big : ∀ i, ℵ₁ < a i)
    (Q : Point ν → Set I) (size : ∀ ξ, #(Q ξ) ≤ ℵ₁) :
    ∃ (D : Point ν → Section a) (C : Set (Point ν)), IsClub C ∧
      ∀ B : Set (Point ν), (∀ i, #B < a i) → ∀ seed : Section a,
      ∃ c : Section a, (∀ i, seed i < c i) ∧
      ∀ γ ∈ C, ∀ ξ ∈ B, ξ < γ →
      ∀ S ⊆ Q ξ, S.Countable → (∀ τ, OnSupport a S τ → τ < ν) →
        ∃ W ⊆ Iio γ, W.Finite ∧ ∀ i ∈ S, ∃ z ∈ W, D z i = c i := by
  classical
  have h : QuietThrough ν := by
    intro L le hs
    exact quiet L (le.lt_of_ne (fun eq => reg.not_isSingular (eq ▸ hs))) hs
  obtain ⟨V,num,read⟩ := h.strict_simultaneous_reading (high.trans_eq reg.cof_ord.symm) hr big
  let P := ⋃ ξ, V (Q ξ)
  have uncount := aleph0_lt_aleph_one.trans high
  have bound : #P ≤ ν := union_size uncount.le (mk_ord_toType _).le
    (fun ξ => (num (Q ξ)).le)
  obtain ⟨e⟩ : Nonempty (P ↪ Point ν) := bound.trans_eq (mk_ord_toType _).symm
  let zero : Section a := fun i => Ordinal.ToType.mk ⟨0,(hr i).ord_pos⟩
  let D := Function.extend e (fun v : P => v.val) (fun _ => zero)
  let code (ξ : Point ν) (v : V (Q ξ)) : Point ν :=
    e ⟨v.val,mem_iUnion.mpr ⟨ξ,v.property⟩⟩
  have decode (ξ : Point ν) (v : V (Q ξ)) : D (code ξ v) = v.val :=
    e.injective.extend_apply (fun w : P => w.val) (fun _ => zero)
      ⟨v.val,mem_iUnion.mpr ⟨ξ,v.property⟩⟩
  obtain ⟨C,club,early⟩ := ShelahGuessing.closure_club reg uncount
    (fun ξ => range (code ξ)) (fun ξ => mk_range_le.trans_lt (num (Q ξ)))
  refine ⟨D,C,club,?_⟩
  intro B width seed
  have small : ∀ T ∈ Q '' B, #T ≤ ℵ₁ := forall_mem_image.mpr fun ξ _ => size ξ
  obtain ⟨c,above,ok⟩ := read (Q '' B) (fun i => mk_image_le.trans_lt (width i)) small seed
  refine ⟨c,above,?_⟩
  intro γ hγ ξ hξ lt S sub cnt low
  obtain ⟨W,inV,fin,hit⟩ := ok (Q ξ) (mem_image_of_mem Q hξ) S sub cnt low
  let m (w : W) : Point ν := code ξ ⟨w.val,inV w.property⟩
  let := fin.to_subtype
  refine ⟨range m,range_subset_iff.mpr (fun w : W => early γ hγ ξ lt
    (mem_range_self (⟨w.val,inV w.property⟩ : V (Q ξ)))),finite_range m,?_⟩
  intro i hi
  obtain ⟨w,hw,eq⟩ := hit i hi
  refine ⟨m ⟨w,hw⟩,mem_range_self _,?_⟩
  exact (congrFun (decode ξ ⟨w,inV hw⟩) i).trans eq

end InfinitaryCombinatorics.PCF
