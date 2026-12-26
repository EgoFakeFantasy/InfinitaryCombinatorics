import InfinitaryCombinatorics.Principles.ShelahGuessing.Defs

/-! # Cutting a countable table

Every proper initial segment of a well-order is determined by its least
omitted element. Differences of two such cuts (allowing the full set as
an initial segment) therefore give only countably many intervals.
-/

namespace InfinitaryCombinatorics.ShelahGuessing

open Set Cardinal Ordinal
universe u
variable {X : Type u} [LinearOrder X] {T t w L : Set X}

/-- All initial segments, including the full set. -/
def segments (T : Set X) : Set (Set X) :=
  insert T ((fun x => T ∩ Iio x) '' T)

/-- Countably infinite intervals with no greatest member. -/
def cuts (T : Set X) : Set (Set X) :=
  {t ∈ image2 (· \ ·) (segments T) (segments T) |
    #t = ℵ₀ ∧ ∀ x ∈ t, ∃ y ∈ t, x < y}

theorem cuts_size (ht : #T ≤ ℵ₀) : #(cuts T) ≤ ℵ₀ := by
  have hs : (segments T).Countable :=
    ((le_aleph0_iff_set_countable.mp ht).image _).insert _
  exact le_aleph0_iff_set_countable.mpr
    ((hs.image2 hs (· \ ·)).mono (fun _ h => h.1))

theorem cuts_spec (hm : t ∈ cuts T) :
    t ⊆ T ∧ #t = ℵ₀ ∧ ∀ x ∈ t, ∃ y ∈ t, x < y := by
  refine ⟨?_,hm.2⟩
  obtain ⟨a,ha,b,_,he⟩ := hm.1
  have hs : a ⊆ T := by
    rcases ha with h | ⟨x,_,h⟩
    · exact (show a = T from h).subset
    · exact h ▸ inter_subset_left
  exact he ▸ sdiff_subset.trans hs

variable [WellFoundedLT X]

/-- An arbitrary downward cut in the ambient order can be recovered
from T itself, regardless of the cardinality of the ambient order. -/
theorem mem_segments (T : Set X) (hL : ∀ {x y : X}, x ≤ y → y ∈ L → x ∈ L) :
    T ∩ L ∈ segments T := by
  by_cases h : T ⊆ L
  · rw [inter_eq_self_of_subset_left h]
    exact mem_insert _ _
  have hn := Set.not_subset.mp h
  let a := wellFounded_lt.min (T \ L) hn
  have ha : a ∈ T \ L := wellFounded_lt.min_mem _ _
  refine Or.inr ⟨a,ha.1,?_⟩
  ext x
  refine ⟨fun hx => ⟨hx.1,?_⟩,fun hx => ⟨hx.1,?_⟩⟩
  · by_contra hxl
    exact (show x < a from hx.2).not_ge
      (WellFoundedLT.min_le (show x ∈ T \ L from ⟨hx.1,hxl⟩))
  · exact lt_of_not_ge (fun hax => ha.2 (hL hax hx.2))

theorem omega_sequence {A : Set X} (h : ℵ₀ ≤ #A) :
    ∃ f : ℕ → X, StrictMono f ∧ ∀ n, f n ∈ A := by
  have ho := (omega0_le_ord.mpr h).trans (ord_le_type (α := A) LT.lt)
  choose f hf using fun n : ℕ => typein_surj _ ((natCast_lt_omega0 n).trans_le ho)
  refine ⟨fun n => (f n).val,fun i j hij => ?_,fun n => (f n).property⟩
  change f i < f j
  rw [← typein_lt_typein LT.lt,hf,hf]
  exact Nat.cast_lt.mpr hij

/-- Retain an infinite hit above a prescribed lower cut. The upper cut
is the downward closure of an increasing ω-sequence of hits. -/
theorem cut_hit (ht : #T ≤ ℵ₀) (hL : ∀ {x y : X}, x ≤ y → y ∈ L → x ∈ L)
    (h : ℵ₀ ≤ #((T ∩ w) \ L : Set X)) :
    ∃ t ∈ cuts T, t ⊆ T \ L ∧ #(t ∩ w : Set X) = ℵ₀ := by
  obtain ⟨f,hf,hm⟩ := omega_sequence h
  let U : Set X := {x | ∃ n, x ≤ f n}
  have hu : T ∩ U ∈ segments T := by
    apply mem_segments
    rintro x y hxy ⟨n,hyn⟩
    exact ⟨n,hxy.trans hyn⟩
  let t := (T ∩ U) \ (T ∩ L)
  have hsub : t ⊆ T \ L := fun x hx => ⟨hx.1.1,fun hxl => hx.2 ⟨hx.1.1,hxl⟩⟩
  have hfm (n : ℕ) : f n ∈ t ∩ w :=
    ⟨⟨⟨(hm n).1.1,n,le_rfl⟩,fun hh => (hm n).2 hh.2⟩,(hm n).1.2⟩
  have hi := (infinite_range_of_injective hf.injective).mono
    (range_subset_iff.mpr hfm)
  have hlo : ℵ₀ ≤ #(t ∩ w : Set X) := aleph0_le_mk_iff.mpr hi.to_subtype
  have hhi : #t ≤ ℵ₀ := (mk_le_mk_of_subset (hsub.trans sdiff_subset)).trans ht
  have hm' : #(t ∩ w : Set X) ≤ #t := mk_le_mk_of_subset inter_subset_left
  refine ⟨t,⟨mem_image2_of_mem hu (mem_segments T hL),
    le_antisymm hhi (hlo.trans hm'),?_⟩,hsub,le_antisymm (hm'.trans hhi) hlo⟩
  intro x hx
  obtain ⟨n,hn⟩ := hx.1.2
  exact ⟨f (n + 1),(hfm _).1,hn.trans_lt (hf (Nat.lt_succ_self _))⟩

theorem cut_hit_unrestricted (ht : #T ≤ ℵ₀) (h : ℵ₀ ≤ #(T ∩ w : Set X)) :
    ∃ t ∈ cuts T, #(t ∩ w : Set X) = ℵ₀ := by
  obtain ⟨t,hm,_,he⟩ := cut_hit (L := ∅) (w := w) ht
    (fun _ hy => hy.elim) (by simpa using h)
  exact ⟨t,hm,he⟩

end InfinitaryCombinatorics.ShelahGuessing
