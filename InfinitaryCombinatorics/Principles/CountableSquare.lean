import InfinitaryCombinatorics.Principles.OmegaLadders

namespace InfinitaryCombinatorics
open Set Cardinal Ordinal
universe u

theorem LadderAt.short {X : Type u} [LinearOrder X] [WellFoundedLT X]
    {x : X} {f : ℕ → X} (hf : LadderAt f x) :
    typeLT (range f) ≤ (ℵ₀ : Cardinal.{u}).ord := by
  by_contra! h
  obtain ⟨a,ha⟩ := typein_surj _ h
  have he : #(Iio a) = ℵ₀ := (congrArg Ordinal.card ha).trans (card_ord _)
  have hl := (hf.initial_finite (hf.club.1 a.property)).lt_aleph0
  apply hl.not_ge
  rw [← he]
  exact ⟨⟨fun t => ⟨t.val.val,t.val.property,t.property⟩,fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun t : ↥(range f ∩ Iio a.val) => t.val) h))⟩⟩

/-- The first infinite parameter needs no combinatorial hypothesis. -/
theorem jensenSquare_aleph0 : JensenSquare (ℵ₀ : Cardinal.{u}) := by
  classical
  let X := (Order.succ (ℵ₀ : Cardinal.{u})).ord.ToType
  have step (x : X) (hx : x ∈ PcfProject.StrictLimitPoints univ) : ∃ f, LadderAt f x := by
    have hsize : #X = Order.succ ℵ₀ := mk_ord_toType _
    have hi := mk_Iio_lt x (by rw [hsize]; exact (type_toType _).symm)
    rw [hsize,Order.lt_succ_iff] at hi
    letI : Countable (Iio x) := mk_le_aleph0_iff.mp hi
    obtain ⟨a,ha⟩ := hx.1
    letI : Nonempty (Iio x) := ⟨⟨a,ha⟩⟩
    obtain ⟨f,hf⟩ := exists_surjective_nat (Iio x)
    obtain ⟨g,hg,_⟩ := ladder_inside hx f (by
      intro y hy
      obtain ⟨n,hn⟩ := hf ⟨y,hy⟩
      exact ⟨n,by rw [hn]⟩)
    exact ⟨g,hg⟩
  let C (x : X) := if h : x ∈ PcfProject.StrictLimitPoints univ then
      range (step x h).choose else ∅
  have aux (x) (hx : x ∈ PcfProject.StrictLimitPoints univ) :
      ClubBelow (C x) x ∧ typeLT (C x) ≤ (ℵ₀ : Cardinal.{u}).ord ∧
        ∀ y < x, y ∉ PcfProject.StrictLimitPoints (C x) := by
    have hC : C x = range (step x hx).choose := dif_pos hx
    rw [hC]
    have hf := (step x hx).choose_spec
    exact ⟨hf.club,hf.short,fun _ hy => hf.no_acc hy⟩
  exact ⟨C,⟨fun x hx => (aux x hx).1,fun x hx y hy ha =>
    ((aux x hx).2.2 y hy ha).elim⟩,fun x hx => (aux x hx).2.1⟩

end InfinitaryCombinatorics
