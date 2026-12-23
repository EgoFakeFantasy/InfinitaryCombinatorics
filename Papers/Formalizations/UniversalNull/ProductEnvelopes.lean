import Formalizations.UniversalNull.ProductMeasures

/-! # Reduce unions of new universally null sets to old null envelopes -/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
universe u
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal

/-! Every old lower section of a new null set is null for the
corresponding old law. The law may itself be a nonconstant name in the
first algebra. -/
section
variable {C D : Type} [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]
    {S R : Type} [Preorder S] [Preorder R]
variable (f : Boxes C D S R) {a b : C} {t u : S} {r l : R} {x y : D}

variable {f} {A : CutTable C} {X : RealFamily D}

theorem Boxes.Uniform.down_null (h : f.Uniform) (d : A.Valid ⊤)
    (e : f.rect a t r ≤ x) (m : X.NullAt (f.pushLaw A).bounds x) :
    (f.partAt t r X).NullAt A.bounds a := by
  letI := countable_windows
  choose Y k using m.levels (f.push_valid d).diffuse
  apply RealFamily.null_dense d
  intro b l n
  obtain ⟨c,i,o,u,p,v,q,Z,g⟩ := h.read (fun j : ℕ × Window => Y j.1 j.2) n t r
  refine ⟨c,i,o,RealFamily.null_of_levels d.diffuse fun j => ?_⟩
  have w : f.ReadRow c u v (Y j) (fun W => Z (j,W)) := fun W => g (j,W)
  have s := (f.step (i.trans l) p q).trans e
  refine ⟨_,w.level (T := f.pushLaw A) (A := A) (fun _ _ => rfl) s (k j) ?_⟩
  intro z
  have y : (f.partAt t r X).val z ≤ (f.partAt u r X).val z :=
    f.below_mono p le_rfl le_rfl
  exact (inf_le_inf_left _ y).trans (w.cover s (k j) le_rfl q z)

theorem Boxes.Uniform.down_cut (h : f.Uniform)
    (e : f.rect a t r ≤ x) (m : X.CutNull x) :
    (f.partAt t r X).CutNull a :=
  fun A d => h.down_null d e (m _ (f.push_valid d))

theorem Boxes.push_haar (f : Boxes C D S R) :
    (f.pushLaw (CutTable.fixed C cantorHaar)).bounds = WindowBound.constant D cantorHaar := by
  have y : (f.pushLaw (CutTable.fixed C cantorHaar)) = CutTable.fixed D cantorHaar := by
    unfold pushLaw CutTable.fixed
    congr 1
    funext W q
    dsimp only
    split
    · exact TopHomClass.map_top f.emb
    exact BotHomClass.map_bot f.emb
  rw [y,CutTable.fixed_bounds]

theorem Boxes.Uniform.down_haar (h : f.Uniform)
    (e : f.rect a t r ≤ x) (m : X.NullAt (WindowBound.constant D cantorHaar) x) :
    (f.partAt t r X).NullAt (WindowBound.constant C cantorHaar) a := by
  haveI : NoAtoms cantorHaar := fairLaw.diffuse
  rw [← f.push_haar] at m
  rw [← CutTable.fixed_bounds]
  exact h.down_null (CutTable.fixed_valid C cantorHaar) e m

end

/-! To lift one old null hull, it suffices to cover the lower
sections of the new family on all subrectangles. The uniform reading
lemma supplies an old real name wherever the inclusion is tested. -/
section
variable {C D : Type} [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]
    {S R : Type} [Preorder S] [Preorder R]
variable (f : Boxes C D S R) {a b : C} {t u : S} {r l : R} {x y : D}

variable {f} {A : CutTable C} {T : CutTable D} {X : RealFamily D} {B : RealFamily C}

theorem Boxes.Uniform.up_null (h : f.Uniform) (da : A.Valid ⊤) (d : T.Valid ⊤) (v : f.LawAt a t r T A)
    (m : B.NullAt A.bounds a)
    (cover : ∀ u ≤ t, ∀ l ≤ r, ∀ w, a ⊓ (f.partAt u l X).val w ≤ B.val w) :
    X.NullAt T.bounds (f.rect a t r) := by
  obtain ⟨H,k,c⟩ := m
  have y : X.NullAt (f.pushLaw A).bounds (f.rect a t r) := by
    refine ⟨H.up f.emb,show H.bound.up f.emb = _ by rw [k]; rfl,?_⟩
    apply h.detect (Y := RealFamily.ofHull (H.shell.up f.emb))
    intro b i _ u j l q w p
    change f.rect b u l ≤ (H.shell.up f.emb).belongs (f.emb ∘ w)
    rw [← NullHull.belongs_up]
    exact (f.reflect _ _).mpr ((le_inf i ((le_inf i p).trans (cover u j l q w))).trans (c w))
  have g := f.push_valid da
  apply RealFamily.null_of_levels d.diffuse
  intro j
  obtain ⟨Z,e⟩ := y.levels g.diffuse j
  exact ⟨Z,e.replace fun W => (v W (precision j)).symm⟩

def Boxes.envelope (f : Boxes C D S R) (X : RealFamily D) (t : S) (r : R) :=
  RealFamily.union fun u : Iic t => f.partAt u.val r X

theorem Boxes.ReadRow.envelope {Y : ℕ → Window → D} {Z : ℕ → Window → C}
    (d : A.Valid ⊤) (v : f.LawAt a t r T A) (k : f.rect a t r ≤ x) (q : r ≤ l)
    (m : ∀ j, OpenLevel X T.bounds x j (Y j))
    (e : ∀ j, f.ReadRow a t r (Y j) (Z j)) :
    (f.envelope X t l).NullAt A.bounds a := by
  apply RealFamily.null_of_levels d.diffuse
  intro j
  refine ⟨Z j,(e j).level v k (m j) fun w => ?_⟩
  change a ⊓ (⨆ u : Iic t, (f.partAt u.val l X).val w) ≤ _
  rw [inf_iSup_eq]
  exact iSup_le fun u => (e j).cover k (m j) u.property q w

end

/-! An existential choice can require a refinement of both side
conditions. Consequently we take the union of all smaller sections,
without commuting a right adjoint with an arbitrary supremum. -/
section
variable {C D : Type} [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]
    {S R : Type} [Preorder S] [Preorder R]
variable (f : Boxes C D S R) {a b : C} {t u : S} {r l : R} {x y : D}

variable {I : Type}

theorem Boxes.below_join (F : I → D) (k : ∀ i, ∀ u ≤ t, ∀ l ≤ r, f.below u l (F i) ≤ a) :
    f.below t r (⨆ i, F i) ≤ a := by
  rw [← disjoint_compl_right_iff,disjoint_iff]
  by_contra n
  obtain ⟨i,m⟩ := compatible_piece (f.pos n t r)
    (f.le_below.mp (le_trans inf_le_left (le_refl (f.below t r (⨆ i, F i)))))
  obtain ⟨b,d,g,u,e,l,y,z⟩ := f.refine m inf_le_left
  have h := (f.le_below.mpr (z.trans inf_le_right)).trans (k i u e l y)
  exact g (bot_unique ((le_inf h (d.trans inf_le_right)).trans inf_compl_eq_bot.le))

theorem Boxes.part_union (X : I → RealFamily D) (t : S) (r : R) {u : S} {l : R}
    (p : u ≤ t) (q : l ≤ r) (w : ℕ → C) :
    (f.partAt u l (RealFamily.union X)).val w ≤
      (RealFamily.union fun j : I × Iic r => f.envelope (X j.1) t j.2.val).val w := by
  refine f.below_join (fun i => (X i).val (f.emb ∘ w)) ?_
  intro i v d k e
  exact le_iSup_of_le (⟨i,⟨k,e.trans q⟩⟩ : I × Iic r)
    (le_iSup_of_le (⟨v,d.trans p⟩ : Iic t) le_rfl)

theorem Boxes.envelope_cover (X : I → RealFamily D) (t : S) (r : R) (w : ℕ → C) :
    (RealFamily.union fun j : I × Iic r => f.envelope (X j.1) t j.2.val).val w ≤
      (RealFamily.union fun j : (I × Iic r) × Iic t =>
        f.partAt j.2.val j.1.2.val (X j.1.1)).val w :=
  iSup_le fun i => iSup_le fun u => le_iSup_of_le (i,u) le_rfl

end

/-! Each input contributes at most one old null set per small
side condition. The old set contains all refinements in the larger,
closed side order. All inputs use the same law and old support. -/
section
variable {D : Type} [CompleteBooleanAlgebra D] {S R : Type} [Preorder S] [Preorder R]
    (f : Boxes SetAlgebra D S R)
    {p q : Prep fairLaw SetOrder} {t u : S} {r l : R} {x : D}
variable {a b : SetAlgebra} {A : CutTable SetAlgebra} {T : CutTable D}
    {X : Set ℕ → RealFamily D}

variable {f}

theorem Boxes.Uniform.envelopes (h : f.Uniform)
    (d : A.Valid ⊤) (e : T.Valid ⊤) (v : f.LawAt a t r T A) (n : a ≠ ⊥)
    (m : ∀ i, (X i).NullAt T.bounds (f.rect a t r)) :
    ∃ b ≤ a, b ≠ ⊥ ∧ ∃ u ≤ t, ∀ j : Set ℕ × Iic r,
      (f.envelope (X j.1) u j.2.val).NullAt A.bounds b := by
  letI := countable_windows
  choose Y k using fun i => (m i).levels e.diffuse
  obtain ⟨b,g,o,u,p,z⟩ := h mk_set_nat.le
    (fun i (w : ℕ × Window) => Y i w.1 w.2) a n t
  refine ⟨b,g,o,u,p,fun j => ?_⟩
  obtain ⟨l,q,Z,y⟩ := z j.1 j.2.val
  have w := f.step g p (q.trans j.2.property)
  exact Boxes.ReadRow.envelope (Z := Function.curry Z) d (v.narrow w)
    w q (k j.1) (fun i W => y (i,W))

theorem Boxes.envelope_sub {I : Type} (Y : I → RealFamily D)
    (m : ∀ z, f.rect a t r ⊓ (RealFamily.union X).val z ≤ (RealFamily.union Y).val z)
    (w : ℕ → SetAlgebra) :
    a ⊓ (RealFamily.union fun j : Set ℕ × Iic r => f.envelope (X j.1) t j.2.val).val w ≤
      (RealFamily.union fun j : (I × Iic r) × Iic t =>
        f.partAt j.2.val j.1.2.val (Y j.1.1)).val w := by
  apply le_trans _ (f.envelope_cover Y t r w)
  change a ⊓ (⨆ i : Set ℕ × Iic r, ⨆ u : Iic t, (f.partAt u.val i.2.val (X i.1)).val w) ≤ _
  rw [inf_iSup_eq]
  refine iSup_le fun i => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun u => le_trans ?_ (f.part_union Y t r u.property i.2.property w)
  apply (f.part_member _ _).mpr
  refine le_trans ?_ (m _)
  exact le_inf (f.step inf_le_left u.property i.2.property)
    ((f.step inf_le_right le_rfl le_rfl).trans
      (((f.part_member (X i.1) w).mp le_rfl).trans
        (le_iSup (fun j => (X j).val (f.emb ∘ w)) i.1)))

theorem Boxes.Uniform.old_union {I : Type} [Nonempty I] {Y : I → RealFamily D}
    (h : f.Uniform) (small : #R ≤ 𝔠) (large : #S ≤ #CoverIndex) (size : #I ≤ #CoverIndex)
    (d : A.Valid ⊤) (e : T.Valid ⊤) (v : f.LawAt a t r T A)
    (m : ∀ i, (Y i).CutNull (f.rect a t r))
    (cover : ∀ w, f.rect a t r ⊓ (RealFamily.union X).val w ≤ (RealFamily.union Y).val w)
    (k : ∀ j : Set ℕ × Iic r, (f.envelope (X j.1) t j.2.val).NullAt A.bounds a) :
    (RealFamily.union X).NullAt T.bounds (f.rect a t r) := by
  haveI : Nonempty (Iic t) := ⟨⟨t,le_rfl⟩⟩
  haveI : Nonempty (Iic r) := ⟨⟨r,le_rfl⟩⟩
  have p : #(Set ℕ × Iic r) ≤ 𝔠 := bounded_prod le_rfl mk_set_nat.le ((mk_subtype_le _).trans small)
  have y : 𝔠 ≤ #CoverIndex := (small_wide fairLaw).big.trans_eq cover_size.symm
  have q : #((I × Iic r) × Iic t) ≤ #CoverIndex :=
    bounded_prod y (bounded_prod y size (((mk_subtype_le _).trans small).trans y))
      ((mk_subtype_le _).trans large)
  have o := set_covered_at q p d (X := fun j : (I × Iic r) × Iic t =>
    f.partAt j.2.val j.1.2.val (Y j.1.1)) (fun j =>
      h.down_cut (f.step le_rfl j.2.property j.1.2.property) (m j.1.1))
    k (Boxes.envelope_sub Y cover)
  exact h.up_null d e v o fun u i l j w => inf_le_right.trans (f.part_union X t r i j w)

theorem Boxes.Uniform.covered {I : Type} [Nonempty I] {Y : I → RealFamily D}
    (h : f.Uniform) (small : #R ≤ 𝔠) (large : #S ≤ #CoverIndex) (size : #I ≤ #CoverIndex)
    (e : T.Valid ⊤) (m : ∀ i, (X i).NullAt T.bounds x) (n : ∀ i, (Y i).CutNull x)
    (cover : ∀ z, x ⊓ (RealFamily.union X).val z ≤ (RealFamily.union Y).val z) :
    (RealFamily.union X).NullAt T.bounds x := by
  apply RealFamily.null_dense e
  intro y l k
  obtain ⟨c,nc,t,r,d⟩ := f.find k
  obtain ⟨a,z,g,u,q,s,w,A,o,v⟩ := h.read_law e nc t r
  have le := (f.step z q w).trans d
  obtain ⟨b,i,j,t',p,bounds⟩ := h.envelopes (X := X) o e v g fun n =>
    (m n).mono (le.trans l)
  have y' := f.step i p (le_refl s)
  have r' := y'.trans (le.trans l)
  exact ⟨_,y'.trans le,f.pos j t' s,h.old_union (X := X) (Y := Y) small large size o e
    (v.narrow y') (fun i L a => (n i L a).mono r')
    (fun w => (inf_le_inf_right _ r').trans (cover w)) bounds⟩

theorem Boxes.Uniform.universal (h : f.Uniform) (small : #R ≤ 𝔠)
    (large : #S ≤ #CoverIndex) (m : ∀ i, (X i).CutNull x) :
    (RealFamily.union X).CutNull x := by
  have s : #(Set ℕ) ≤ #CoverIndex :=
    mk_set_nat.le.trans ((small_wide fairLaw).big.trans_eq cover_size.symm)
  exact fun T e => h.covered (X := X) (Y := X) small large s e (fun i => m i T e)
    m (fun _ => inf_le_right)

end

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
