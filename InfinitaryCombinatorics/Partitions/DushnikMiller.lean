import InfinitaryCombinatorics.Partitions.Sparse

/-! The Erdős–Dushnik–Miller partition relation at every infinite
cardinal. At a regular cardinal take singletons. At a singular cardinal
take blocks of cofinally increasing sizes and bound their neighbourhoods
before passing to the next stage. -/
namespace InfinitaryCombinatorics
open Set Cardinal
universe u
namespace DushnikMiller

variable {V : Type u} {κ : Cardinal.{u}} {s : Set V}
variable (c : PairColoring V Bool)

def forbidden (s b : Set V) := ⋃ x : b, block c s x.val

set_option maxHeartbeats 600000 in
theorem build_blocks (hk : ℵ₀ ≤ κ) (hs : #s = κ)
    (d : Index κ → Cardinal.{u})
    (hstep : ∀ i, ∀ t ⊆ s, #t = κ → ∃ b ⊆ t, b.Nonempty ∧ d i ≤ #b ∧
      c.Monochromatic b false ∧ #(forbidden c s b) < κ) :
    ∃ t ⊆ s, c.Monochromatic t false ∧ κ.ord.cof ≤ #t ∧ ∀ i, d i ≤ #t := by
  classical
  let B (i : Index κ) := {b : Set V // b ⊆ s ∧ b.Nonempty ∧ d i ≤ #b ∧
    c.Monochromatic b false ∧ #(forbidden c s b) < κ}
  let old (i : Index κ) (p : ∀ j, j < i → B j) :=
    ⋃ j : Iio i, forbidden c s (p j.val j.property).val
  have step (i : Index κ) (p : ∀ j, j < i → B j) :
      ∃ b : B i, b.val ⊆ s \ old i p := by
    have hu : #(old i p) < κ := union_small (lt_ord.mp (Ordinal.typein_lt_self i)) hk _
      (fun j : Iio i => (p j.val j.property).property.2.2.2.2)
    obtain ⟨b,hb,ht⟩ := hstep i _ diff_subset (remove_small hk hs hu)
    exact ⟨⟨b,hb.trans diff_subset,ht⟩,hb⟩
  let f : ∀ i, B i := wellFounded_lt.fix fun i p => (step i p).choose
  have hf i : (f i).val ⊆ s \ old i (fun j _ => f j) := by
    have e : f i = (step i (fun j _ => f j)).choose := wellFounded_lt.fix_eq _ i
    rw [e]
    exact (step i (fun j _ => f j)).choose_spec
  have cross {i j : Index κ} (hij : i < j) {x y : V}
      (hx : x ∈ (f i).val) (hy : y ∈ (f j).val) : x ≠ y ∧ c.color x y = false := by
    have h : y ∉ block c s x := fun h => (hf j hy).2
      (mem_iUnion.mpr ⟨⟨i,hij⟩,mem_iUnion.mpr ⟨⟨x,hx⟩,h⟩⟩)
    have ne : x ≠ y := fun e => h (Or.inl e.symm)
    exact ⟨ne,Bool.eq_false_iff.mpr fun k => h (Or.inr ⟨(hf j hy).1,ne.symm,k⟩)⟩
  let t := ⋃ i, (f i).val
  have sub (i) : (f i).val ⊆ t := subset_iUnion (fun i => (f i).val) i
  refine ⟨t,iUnion_subset (fun i => (f i).property.1),?_,?_,
    fun i => (f i).property.2.2.1.trans (mk_le_mk_of_subset (sub i))⟩
  · intro x hx y hy hn
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    rcases lt_trichotomy i j with h|rfl|h
    · exact (cross h hi hj).2
    · exact (f i).property.2.2.2.1 _ hi _ hj hn
    · exact (c.symm _ _).trans (cross h hj hi).2
  · choose p hp using fun i => (f i).property.2.1
    let g (i : Index κ) : t := ⟨p i,sub i (hp i)⟩
    have inj : Function.Injective g := by
      intro i j e
      have same : p i = p j := congrArg Subtype.val e
      exact le_antisymm (le_of_not_gt fun h => (cross h (hp j) (hp i)).1 same.symm)
        (le_of_not_gt fun h => (cross h (hp i) (hp j)).1 same)
    exact (mk_ord_toType _).ge.trans (mk_le_of_injective inj)

set_option maxHeartbeats 600000 in
theorem large_false (hn : ¬ ∃ t : Set V, #t = ℵ₀ ∧ c.Monochromatic t true)
    (hk : ℵ₀ ≤ κ) (hs : #s = κ) : ∃ t ⊆ s, #t = κ ∧ c.Monochromatic t false := by
  classical
  refine wellFounded_lt.induction (C := fun ν : Cardinal.{u} => ∀ {a : Set V}, ℵ₀ ≤ ν →
    #a = ν → ∃ t ⊆ a, #t = ν ∧ c.Monochromatic t false) κ ?_ hk hs
  · intro κ ih s hk hs
    obtain ⟨a,has,ha,hdeg⟩ := sparse c hk hs hn
    obtain ⟨d,hd,hcof,hbound⟩ := indices hk
    rcases (Ordinal.cof_ord_le κ).lt_or_eq with hsing|hreg
    · have step (i : Index κ) (t : Set V) (ht : t ⊆ a) (he : #t = κ) :
          ∃ b ⊆ t, b.Nonempty ∧ d i ≤ #b ∧ c.Monochromatic b false ∧ #(forbidden c a b) < κ := by
        have ho : ℵ₀ < κ := hk.lt_of_ne (by rintro rfl; simp at hsing)
        let μ := max ℵ₀ (d i)
        have hm : μ < κ := max_lt ho (hd i)
        let F (j : Index κ) := {x ∈ t | #(block c a x) ≤ d j}
        have ex : ∃ j, μ ≤ #(F j) := by
          by_contra! h
          have cover : t ⊆ ⋃ j, F j := by
            intro x hx
            obtain ⟨j,hj⟩ := hbound _ (hdeg _ (ht hx))
            exact mem_iUnion.mpr ⟨j,hx,hj⟩
          exact he.not_lt ((mk_le_mk_of_subset cover).trans_lt (union_bounded
            ((mk_ord_toType _).trans_lt hsing) hk F hm (fun j => (h j).le)))
        obtain ⟨j,hj⟩ := ex
        obtain ⟨w,hw,hw'⟩ := le_mk_iff_exists_subset.mp hj
        obtain ⟨b,hb,hb',hmono⟩ := ih μ hm (le_max_left _ _) hw'
        have sub := hb.trans hw
        refine ⟨b,sub.trans (sep_subset _ _),?_,(le_max_right _ _).trans_eq hb'.symm,hmono,?_⟩
        · exact (infinite_coe_iff.mp (aleph0_le_mk_iff.mp
            ((le_max_left _ _).trans_eq hb'.symm))).nonempty
        · exact union_bounded (hb'.trans_lt hm) hk _ (hd j) (fun x : b => (sub x.property).2)
      obtain ⟨u,hu,hc,_,hb⟩ := build_blocks c hk ha d step
      refine ⟨u,hu.trans has,le_antisymm ((mk_le_mk_of_subset hu).trans_eq ha) ?_,hc⟩
      by_contra! hl
      obtain ⟨i,hi⟩ := hcof hsing _ hl
      exact hi.not_ge (hb i)
    · have step (i : Index κ) (t : Set V) (ht : t ⊆ a) (he : #t = κ) :
          ∃ b ⊆ t, b.Nonempty ∧ (0 : Cardinal.{u}) ≤ #b ∧ c.Monochromatic b false ∧
            #(forbidden c a b) < κ := by
        obtain ⟨x,hx⟩ := (show t.Infinite from infinite_coe_iff.mp
          (aleph0_le_mk_iff.mp (hk.trans_eq he.symm))).nonempty
        refine ⟨{x},singleton_subset_iff.mpr hx,singleton_nonempty _,zero_le,
          fun _ hy _ hz hn => (hn ((mem_singleton_iff.mp hy).trans (mem_singleton_iff.mp hz).symm)).elim,?_⟩
        apply (mk_le_mk_of_subset _).trans_lt (hdeg x (ht hx))
        exact iUnion_subset fun y => by rw [show y.val = x from y.property]
      obtain ⟨u,hu,hc,hb,_⟩ := build_blocks c hk ha (fun _ => 0) step
      exact ⟨u,hu.trans has,le_antisymm ((mk_le_mk_of_subset hu).trans_eq ha)
        (hreg.ge.trans hb),hc⟩

end DushnikMiller

theorem erdos_dushnik_miller {V : Type u} [Infinite V] (c : PairColoring V Bool) :
    (∃ s : Set V, #s = #V ∧ c.Monochromatic s false) ∨
    ∃ s : Set V, #s = ℵ₀ ∧ c.Monochromatic s true := by
  apply or_iff_not_imp_right.mpr
  intro h
  obtain ⟨s,_,hs,hc⟩ := DushnikMiller.large_false c h (aleph0_le_mk V) mk_univ
  exact ⟨s,hs,hc⟩

theorem Asymmetric.dushnikMiller (V : Type u) [Infinite V] :
    Asymmetric V (fun b : Bool => if b then ℵ₀ else #V) := by
  intro c
  rcases erdos_dushnik_miller c with ⟨s,h,k⟩|⟨s,h,k⟩
  · exact ⟨s,false,h,k⟩
  · exact ⟨s,true,h,k⟩

end InfinitaryCombinatorics
