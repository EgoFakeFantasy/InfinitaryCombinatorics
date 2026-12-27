import Formalizations.CHBracket.RamseyParameter
import Formalizations.CHBracket.RamseyFilter

/-!
# Cardinal arithmetic from the embedding property

For regularity any witness suffices. For the strong limit property
choose a witness containing all the columns of a putative injection.
Closure and the size of the source also bound the countable power.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

variable {κ : Cardinal.{0}}

theorem witness (h : IsStronglyRamsey κ) : Nonempty (Witness κ) :=
  ⟨(h.2 (K κ) (fun _ m => m)).choose⟩

theorem regular (h : IsStronglyRamsey κ) : κ.IsRegular := by
  obtain ⟨C⟩ := witness h
  refine ⟨h.1.le,le_of_not_gt fun lt => ?_⟩
  obtain ⟨s,co,size⟩ := Order.exists_cof_eq (Stage κ)
  have size : #s = κ.ord.cof := size.trans (Ordinal.cof_toType _)
  obtain ⟨i,d⟩ := (C.meet (size.trans_lt lt) (P := fun a i => a.val < i)
    (fun a => C.high a.val)).exists
  obtain ⟨j,hj,le⟩ := co i
  exact (d ⟨j,hj⟩).not_ge le

theorem limit (h : IsStronglyRamsey κ) : κ.IsStrongLimit := by
  have nz := (aleph0_pos.trans h.1).ne'
  refine ⟨nz,fun {c} hc => lt_of_not_ge fun le => ?_⟩
  have emb : #(Stage κ) ≤ #(Set (Stage c)) := by
    simp only [Stage,mk_set,mk_ord_toType]
    exact le
  obtain ⟨f⟩ := emb
  obtain ⟨x⟩ : Nonempty (Stage κ) := mk_ne_zero_iff.mp ((mk_ord_toType κ).trans_ne nz)
  let := noMax h.1
  obtain ⟨y,l⟩ := exists_gt x
  let g (a : Stage c) (i : Stage κ) := if a ∈ f i then y else x
  obtain ⟨C,b⟩ := graphs h ((mk_ord_toType c).trans_le hc.le) g
  have d (a : Stage c) : (∀ᶠ i in C.U, a ∈ f i) ∨ ∀ᶠ i in C.U, a ∉ f i := by
    refine C.decides (.edge 1 0 2) ![graph (g a),idx y] ?_ (fun i => a ∈ f i) ?_
    · intro j
      fin_cases j <;> [exact b a;exact C.src y]
    intro i
    exact graph_iff.trans (by simp [g,l.ne])
  let S : Set (Stage c) := {a | ∀ᶠ i in C.U, a ∈ f i}
  have e (a : Stage c) : ∀ᶠ i in C.U, a ∈ f i ↔ a ∈ S := by
    rcases d a with p|p
    · exact p.mono fun _ t => iff_of_true t p
    have no : a ∉ S := fun t => by
      obtain ⟨_,hp,hn⟩ := ((show ∀ᶠ i in C.U, a ∈ f i from t).and p).exists
      exact hn hp
    exact p.mono fun _ t => iff_of_false t no
  have many := C.meet ((mk_ord_toType c).trans_lt hc) e
  obtain ⟨i,hi⟩ := many.exists
  obtain ⟨j,hj,ne⟩ := (many.and (C.free i)).exists
  exact ne (f.injective ((Set.ext hj).trans (Set.ext hi).symm))

theorem inaccessible (h : IsStronglyRamsey κ) : κ.IsInaccessible :=
  isInaccessible_def.mpr ⟨h.1,regular h,limit h⟩

theorem KModel.power (M : KModel κ) {Y : Type} (s : #Y < κ) :
    #(Y → Stage κ) ≤ κ := by
  obtain ⟨a,⟨b⟩⟩ := Hull.enumeration s
  let g (f : Y → Stage κ) (i : Iio a) := idx (f (b i))
  let code (f : Y → Stage κ) : ↥M.W.U :=
    ⟨seq a (g f),M.closed a _ fun i => World.down M.base (entry _)⟩
  have inj : Function.Injective code := by
    intro f t e
    apply funext
    intro y
    obtain ⟨i,rfl⟩ := b.surjective y
    have d : seq a (g f) = seq a (g t) := congrArg Subtype.val e
    have m := (seq_iff (a := i) (f := g f)).mpr rfl
    rw [d] at m
    exact (idx_inj ((seq_iff (a := i) (f := g t)).mp m)).symm
  have u := lift_mk_le_lift_mk_of_injective inj
  simpa only [ZFSet.cardinalMk_coe_sort,M.size,lift_id,lift_uzero,Cardinal.lift_le] using u

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
