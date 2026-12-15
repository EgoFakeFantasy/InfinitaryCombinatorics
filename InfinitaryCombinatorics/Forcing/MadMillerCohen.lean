import InfinitaryCombinatorics.Forcing.MadMillerRead
import InfinitaryCombinatorics.Forcing.CohenTight

/-! A single Miller destruction transfers to a single Cohen real.
This is the Cohen consequence of Chodounský–Guzmán, Proposition 21
(Brendle–Yatabe). We build the Cohen name directly; no equivalence
with arbitrary extensions is needed. -/
namespace InfinitaryCombinatorics.Forcing.MadMiller

open Set MADTheory

variable {s t : List ℕ} {k : List ℕ → ℕ} {a : Set ℕ}

/-- Above each index a whole further cone of labels avoids the set.
Otherwise choose marked successors in every direction recursively. -/
theorem Sparse.avoids (h : Sparse k a) (s : List ℕ) :
    ∃ t, s <:+ t ∧ ∀ u, t <:+ u → k u ∉ a := by
  classical
  by_contra! neg
  choose pick hp using neg
  let D := { t : List ℕ // s <:+ t }
  let hit (t : List ℕ) (l : s <:+ t) : D := ⟨pick t l, l.trans (hp t l).1⟩
  let step (t : D) (i : ℕ) := hit (i :: t.val) (t.property.trans (List.suffix_cons _ _))
  let g : List ℕ → D := List.rec (motive := fun _ => D) (hit s (List.suffix_refl _))
    (fun i _ r => step r i)
  have br (i : ℕ) (u : List ℕ) :
      i :: (g u).val <:+ (g (i :: u)).val ∧ k (g (i :: u)).val ∈ a :=
    hp (i :: (g u).val) ((g u).property.trans (List.suffix_cons _ _))
  apply h (fun u => (g u).val) (fun u => ⟨id,Function.injective_id,fun i => (br i u).1⟩)
  intro u
  refine ⟨(g u).val,List.suffix_refl _,?_,?_⟩
  · induction u with
    | nil => exact Nat.zero_le _
    | cons i u ih => exact (Nat.succ_le_succ ih).trans (br i u).1.length_le
  · cases u with
    | nil => exact (hp s (List.suffix_refl _)).2
    | cons i u => exact (br i u).2

private def pairs (s : List ℕ) : Finset (ℕ × ℕ) :=
  Finset.univ.image fun i : Fin s.reverse.length => (i.val,s.reverse[i.val])

private theorem mem_pairs {i m : ℕ} :
    (i,m) ∈ pairs s ↔ ∃ hi : i < s.reverse.length, s.reverse[i] = m := by
  constructor
  · intro h
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨j.isLt,rfl⟩
  · rintro ⟨hi,rfl⟩
    exact Finset.mem_image.mpr ⟨⟨i,hi⟩,Finset.mem_univ _,rfl⟩

private def stem (s : List ℕ) : Cohen.Poset ℕ :=
  OrderDual.toDual ⟨pairs s,by
    intro i m n hm hn
    obtain ⟨_,rfl⟩ := mem_pairs.mp hm
    obtain ⟨_,rfl⟩ := mem_pairs.mp hn
    rfl⟩

private theorem stem_mono (st : s <:+ t) : stem t ≤ stem s := by
  apply Cohen.stronger.mpr
  rintro ⟨i,m⟩ h
  obtain ⟨hi,rfl⟩ := mem_pairs.mp h
  have l := List.reverse_prefix.mpr st
  exact mem_pairs.mpr ⟨hi.trans_le l.length_le,(l.getElem hi).symm⟩

private theorem stem_compare (c : Compatible (stem s) (stem t)) :
    s <:+ t ∨ t <:+ s := by
  suffices ∀ x y : List ℕ, Compatible (stem x) (stem y) →
      x.reverse.length ≤ y.reverse.length → x <:+ y by
    rcases le_total s.reverse.length t.reverse.length with l | l
    · exact .inl (this s t c l)
    obtain ⟨p,ps,pt⟩ := c
    exact .inr (this t s ⟨p,pt,ps⟩ l)
  rintro x y ⟨p,px,py⟩ l
  apply List.reverse_prefix.mp
  apply List.prefix_iff_eq_take.mpr
  apply List.ext_getElem (by rw [List.length_take,min_eq_left l])
  intro i hx _
  rw [List.getElem_take]
  exact Cohen.assigns p _ _ _
    (Cohen.stronger.mp px (mem_pairs.mpr ⟨hx,rfl⟩))
    (Cohen.stronger.mp py (mem_pairs.mpr ⟨hx.trans_le l,rfl⟩))

private theorem stem_dense (p : Cohen.Poset ℕ) (m : ℕ) :
    ∃ s, stem s ≤ p ∧ m ≤ s.length := by
  classical
  have fill (i : ℕ) : ∃ a : ℕ, ∀ b, (i,b) ∈ Cohen.graph p → a = b := by
    by_cases h : i ∈ Cohen.support p
    · obtain ⟨a,ha⟩ := Cohen.mem_support.mp h
      exact ⟨a,fun b => Cohen.assigns _ i a b ha⟩
    exact ⟨0,fun b e => (h (Cohen.mem_support.mpr ⟨b,e⟩)).elim⟩
  choose b hb using fill
  obtain ⟨n,hn⟩ := (Cohen.support p).finite_toSet.bddAbove
  let N := max m (n+1)
  let s := (List.ofFn fun i : Fin N => b i.val).reverse
  refine ⟨s,Cohen.stronger.mpr ?_,by simp [s,N]⟩
  rintro ⟨i,k⟩ hi
  have l : i ≤ n := hn (Cohen.mem_support.mpr ⟨k,hi⟩)
  have hN : i < N := (Nat.lt_succ_of_le l).trans_le (le_max_right _ _)
  exact mem_pairs.mpr ⟨by simpa [s] using hN,by simp [s,hb _ _ hi]⟩

/-- Read the label at every initial segment of the Cohen real. -/
noncomputable def transfer (k : List ℕ → ℕ) (n : ℕ) : Completion (Cohen.Poset ℕ) :=
  ⨆ s, ⨆ _ : k s = n, cone (stem s)

theorem transfer_infinite (grow : ∀ s, s.length ≤ k s) : InfiniteName (transfer k) := by
  intro m
  apply top_unique
  apply Heyting.Regular.coe_le_coe.mp
  intro p _
  apply cone_le.mp
  refine cone_le_iSup_iff.mpr ?_
  intro q _
  obtain ⟨s,sq,ms⟩ := stem_dense q m
  exact ⟨_,sq,k s,le_iSup_of_le (ms.trans (grow s))
    (le_iSup_of_le s (le_iSup_of_le rfl le_rfl))⟩

/-- The Cohen transfer needs only a dense collection of avoiding cones. -/
theorem transfer_finite_of_avoids (h : ∀ s, ∃ t, s <:+ t ∧ ∀ u, t <:+ u → k u ∉ a) :
    finiteOn (transfer k) a = ⊤ := by
  apply top_unique
  apply Heyting.Regular.coe_le_coe.mp
  intro p _
  apply cone_le.mp
  refine cone_le_iSup_iff.mpr ?_
  intro q _
  obtain ⟨s,sq,_⟩ := stem_dense q 0
  obtain ⟨t,st,avoid⟩ := h s
  obtain ⟨b,hb⟩ := (finite_range (fun j : Fin (t.length + 1) => k (t.drop j.val))).bddAbove
  refine ⟨_,(stem_mono st).trans sq,b + 1,le_iInf fun n =>
    le_iInf fun hn => le_iInf fun ha => le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr ?_)⟩
  by_contra ne
  obtain ⟨u,hpos⟩ := positive_inf_join ne
  obtain ⟨e,hu⟩ := positive_inf_join hpos
  subst n
  rcases stem_compare (cone_compat.mp hu) with l | l
  · exact avoid u l ha
  have bound : k u ≤ b := by
    apply hb
    exact ⟨⟨t.length - u.length,by omega⟩,congrArg k (List.suffix_iff_eq_drop.mp l).symm⟩
  exact Nat.not_succ_le_self b (hn.trans bound)

theorem transfer_finite (h : Sparse k a) : finiteOn (transfer k) a = ⊤ :=
  transfer_finite_of_avoids h.avoids

/-- From a local Miller witness, a single globally infinite Cohen name
avoids every member of the same ground family at Boolean value one.
No assumption of almost disjointness is needed in the transfer. -/
theorem destruction_transfer {A : Set (Set ℕ)} {b : Algebra} {v : ℕ → Algebra}
    (pos : b ≠ ⊥) (inf : b ≤ infiniteValue v) (miss : ∀ a ∈ A, b ≤ finiteOn v a) :
    ∃ w : ℕ → Completion (Cohen.Poset ℕ), InfiniteName w ∧
      ∀ a ∈ A, finiteOn w a = ⊤ := by
  obtain ⟨_,⟨p,rfl⟩,l⟩ := cone_dense.2 _ pos
  obtain ⟨R⟩ := reading (l.trans inf)
  exact ⟨transfer R.label,transfer_infinite R.grow,
    fun a ha => transfer_finite (R.sparse (l.trans (miss a ha)))⟩

/-- One Cohen real suffices in the premise. This is the same test used
for Cohen-indestructible MAD families, without duplicating that definition. -/
theorem of_cohen {A : Set (Set ℕ)}
    (cohen : ∀ w : ℕ → Completion (Cohen.Poset ℕ), InfiniteName w →
      (⨅ a : A, finiteOn w a.val) = ⊥) {b : Algebra} {v : ℕ → Algebra}
    (inf : b ≤ infiniteValue v) (miss : ∀ a ∈ A, b ≤ finiteOn v a) : b = ⊥ := by
  by_contra pos
  obtain ⟨w,hw,h⟩ := destruction_transfer pos inf miss
  exact top_ne_bot (bot_unique (show (⊤ : Completion (Cohen.Poset ℕ)) ≤ ⊥ from
    (le_iInf (fun a : A => (h a.val a.property).ge)).trans_eq (cohen w hw)))

theorem preserves_tight {A : Set (Set ℕ)} (h : Tight A) {v : ℕ → Algebra}
    (hv : InfiniteName v) : (⨅ a : A, finiteOn v a.val) = ⊥ :=
  of_cohen (fun _ hw => Cohen.preserves_mad h hw)
    (le_top.trans (infiniteValue_iff.mpr hv).ge) (fun a ha => iInf_le _ (⟨a,ha⟩ : A))

end InfinitaryCombinatorics.Forcing.MadMiller
