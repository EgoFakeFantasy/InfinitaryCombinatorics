import Formalizations.UniversalNull.ProductEnvelopes
import Formalizations.UniversalNull.GuardPositive
import Formalizations.UniversalNull.BoundCoding
import Formalizations.UniversalNull.BoundCodes
import Formalizations.UniversalNull.NoListing

/-! # Preserve the array, cover obstruction and domination lower bound -/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
universe u
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal

/-! The old ordinary witness can be replaced by its null hulls
before lifting. Positivity for the entire lifted array is preserved by
reading each proposed new hull as a lower section. -/
section
variable {C D : Type} [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]
    {S R : Type} [Preorder S] [Preorder R]
variable (f : Boxes C D S R) {a b : C} {t u : S} {r l : R} {x y : D}

variable {f} {J : Type}

theorem Boxes.Uniform.positive (h : f.Uniform) (d : PositiveArray C J) :
    PositiveArray D J := by
  obtain ⟨z,y⟩ := d
  refine ⟨fun i => f.emb ∘ z i,fun X b m n => ?_⟩
  by_contra k
  obtain ⟨a,g,t,r,v⟩ := f.find k
  exact g (y _ a (fun i => (f.part_member _ _).mpr (v.trans (m i))) (h.down_haar v n))

theorem Boxes.Uniform.ordinary (h : f.Uniform) (d : IndexedSeparation C J) :
    ∃ X : J → RealFamily D, (∀ j, (X j).NullAt (WindowBound.constant D cantorHaar) ⊤) ∧
      ∀ x, (RealFamily.union X).NullAt (WindowBound.constant D cantorHaar) x → x = ⊥ := by
  obtain ⟨Y,n,g⟩ := d.ordinary
  choose H eq m using n
  let X (j) := RealFamily.ofHull ((H j).shell.up f.emb)
  have y (j) : ((H j).up f.emb).bound = WindowBound.constant D cantorHaar := by
    change (H j).bound.up _ = _
    rw [eq,← CutTable.fixed_bounds,← f.push_haar]
    rfl
  refine ⟨X,fun j => ⟨(H j).up f.emb,y j,fun _ => inf_le_right⟩,?_⟩
  intro x bad
  by_contra pos
  obtain ⟨a,v,t,r,k⟩ := f.find pos
  obtain ⟨L,b,out⟩ := h.down_haar k bad
  apply v
  refine g a ⟨L,b,fun w => (inf_le_inf_left _ ?_).trans (out w)⟩
  apply iSup_le
  intro j
  apply (f.part_member _ _).mpr
  apply le_iSup_of_le j
  change f.rect ((Y j).val w) t r ≤ ((H j).shell.up f.emb).belongs (f.emb ∘ w)
  rw [← NullHull.belongs_up]
  exact (f.reflect _ _).mpr (by simpa only [top_inf_eq] using m j w)

theorem Boxes.proper (f : Boxes C D S R) (h : (⊤ : C) ≠ ⊥) [Nonempty S] [Nonempty R] : (⊤ : D) ≠ ⊥ :=
  fun k => f.pos h (Classical.arbitrary S) (Classical.arbitrary R)
    (bot_unique (le_top.trans k.le))

theorem Boxes.Uniform.indexed {g : Boxes SetAlgebra D S R} [Nonempty S] [Nonempty R]
    (h : g.Uniform) (small : #R ≤ 𝔠) (large : #S ≤ #CoverIndex) :
    IndexedSeparation D (Set ℕ) :=
  ⟨g.proper set_proper,h.ordinary set_indexed,fun _ _ => h.universal small large⟩

end

/-! The earlier obstruction to small covers applies to all lower
sections at once. The old list of names is still exhaustive locally. -/
section
variable {C D : Type} [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]
    {S R : Type} [Preorder S] [Preorder R]
variable (f : Boxes C D S R) {a b : C} {t u : S} {r l : R} {x y : D}

variable {f} {I J : Type}

theorem Boxes.Uniform.reads (h : f.Uniform) (d : ReadsEveryReal C I) : ReadsEveryReal D I := by
  obtain ⟨z,k⟩ := d
  refine ⟨fun i => f.emb ∘ z i,fun w => top_unique ?_⟩
  rw [← disjoint_compl_right_iff,disjoint_iff]
  by_contra no
  obtain ⟨a,n,t,r,m⟩ := f.find no
  obtain ⟨b,i,u,s,v,l,p,y,e⟩ := h.read w n t r
  have g : (⨆ j, sameBits (f.emb ∘ y) (f.emb ∘ z j)) = ⊤ := by
    simpa only [_root_.map_iSup,sameBits_map,TopHomClass.map_top] using congrArg f.emb (k y)
  have j : f.rect b s l ≤ ⨆ j, sameBits w (f.emb ∘ z j) := by
    rw [← inf_top_eq (f.rect b s l),← g,inf_iSup_eq]
    apply iSup_mono
    intro j
    refine le_sameBits.mpr fun q => ?_
    have eq := le_sameBits.mp (le_refl (sameBits (f.emb ∘ y) (f.emb ∘ z j))) q
    simp only [Function.comp_apply] at eq ⊢
    rw [inf_right_comm,show f.rect b s l ⊓ w q = _ from e q,inf_right_comm,inf_assoc,eq,inf_assoc]
  exact f.pos u s l (bot_unique ((le_inf j ((f.step i v p).trans
    (m.trans inf_le_right))).trans inf_compl_eq_bot.le))

theorem ExcludesCover.smaller [Nonempty I] (d : ExcludesCover C J) (size : #I ≤ #J) :
    ExcludesCover C I := by
  obtain ⟨g,e⟩ := onto_indices size
  intro Y a n m
  exact d (Y ∘ g) a (fun j => n _) (by rw [RealFamily.union_comp _ e]; exact m)

theorem Boxes.Uniform.excludes [Nonempty S] [Nonempty R] [Nonempty J] (h : f.Uniform)
    (size : #(J × S × R) ≤ #J) (d : ExcludesCover C J) : ExcludesCover D J := by
  intro Y b n m
  by_contra k
  obtain ⟨a,o,t,r,e⟩ := f.find k
  haveI : Nonempty (Iic t) := ⟨⟨t,le_rfl⟩⟩
  haveI : Nonempty (Iic r) := ⟨⟨r,le_rfl⟩⟩
  have v : #(J × Iic t × Iic r) ≤ #J := by
    refine le_trans ?_ size
    exact mk_le_of_injective (f := fun p : J × Iic t × Iic r => (p.1,p.2.1.val,p.2.2.val))
      (by
        rintro ⟨i,s,u⟩ ⟨j,k,l⟩ g
        simp only [Prod.mk.injEq] at g ⊢
        exact ⟨g.1,Subtype.ext g.2.1,Subtype.ext g.2.2⟩)
  refine o (d.smaller v (fun j => f.partAt j.2.1.val j.2.2.val (Y j.1)) a
    (fun j => h.down_cut ((f.step le_rfl j.2.1.property j.2.2.property).trans e)
      (n j.1)) ?_)
  intro w
  refine (f.le_below.mpr (e.trans (m (f.emb ∘ w)))).trans
    (f.below_join (fun i => (Y i).val (f.emb ∘ w)) ?_)
  intro i s g u v
  exact le_iSup_of_le (i,⟨s,g⟩,⟨u,v⟩) le_rfl

end

/-! For each new real use all of its coordinatewise lower
sections as candidates for old real names. Whenever a new real has a
local old reading, one of those candidates agrees on that piece. -/
section
variable {C D : Type} [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]
    {S R : Type} [Preorder S] [Preorder R]
variable (f : Boxes C D S R) {a b : C} {t u : S} {r l : R} {x y : D}

theorem Boxes.canonical (e : f.Local a t r x b) : f.Local a t r x (f.below t r x) := by
  refine le_antisymm (le_inf inf_le_left ?_) (le_inf inf_le_left ?_)
  · rw [show f.rect a t r ⊓ x = _ from e,← f.add_base]
    apply (f.reflect _ _).mpr
    apply f.le_below.mpr
    rw [f.add_base]
    exact e.ge.trans inf_le_right
  rw [← f.add_base]
  exact (f.step inf_le_right le_rfl le_rfl).trans (f.below_spec _ _ _)

theorem Digits.major_up (d : Digits C) (i : CompleteLatticeHom C D) (w : ℕ → C) :
    i (d.major.val w) = (d.up i).major.val (i ∘ w) := by
  simp only [Digits.major,RealFamily.diff,_root_.map_iSup,_root_.map_iInf,
    InfHomClass.map_inf,map_compl',Digits.jump_up,Function.comp_apply]

variable {f} {I J : Type}

theorem NoDom.smaller [Nonempty I] (d : NoDom C J) (size : #I ≤ #J) :
    NoDom C I := by
  obtain ⟨g,e⟩ := onto_indices size
  intro F b h
  refine d (F ∘ g) b fun z => ?_
  exact (h z).trans_eq (e.iSup_comp fun i => z.major.val (F i)).symm

theorem Boxes.Uniform.no_dom [Nonempty S] [Nonempty R] [Nonempty J]
    (h : f.Uniform) (size : #(J × S × R) ≤ #J) (d : NoDom C J) : NoDom D J := by
  intro F b m
  by_contra n
  obtain ⟨a,g,t,r,e⟩ := f.find n
  let L (j : J × S × R) := f.below j.2.1 j.2.2 ∘ F j.1
  apply g
  refine d.smaller size L a fun z => ?_
  rw [← disjoint_compl_right_iff,disjoint_iff]
  by_contra bad
  obtain ⟨i,pos⟩ := compatible_piece (f.pos bad t r)
    ((f.step inf_le_left le_rfl le_rfl).trans (e.trans (m (z.up f.emb))))
  obtain ⟨c,v,u,s,_,l,_,w,p,y⟩ := h.pick (F i) pos inf_le_left
  let j : J × S × R := (i,s,l)
  have eq : f.rect c s l ≤ sameBits (F i) (f.emb ∘ L j) :=
    le_sameBits.mpr fun n => f.canonical (b := w n) (le_sameBits.mp y n)
  have major : c ≤ z.major.val (L j) := by
    apply (f.reflect s l).mp
    rw [Digits.major_up]
    exact (le_inf eq (p.trans inf_le_right)).trans ((z.up f.emb).major.change _ _)
  exact u (bot_unique ((le_inf (major.trans (le_iSup (fun i => z.major.val (L i)) j))
    (v.trans inf_le_right)).trans inf_compl_eq_bot.le))

end

/-! A positive array cannot be listed by an index set over which
the universal ideal is closed. A partial single-valued listing is
sufficient for the contradiction. -/
section
variable {C D : Type} [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]
    {S R : Type} [Preorder S] [Preorder R]

variable {I J K : Type}

theorem PositiveArray.no_listing (p : PositiveArray C J) (e : J ↪ K)
    (h : IndexedSeparation C I) : NoListing C I K := by
  obtain ⟨z,d⟩ := p
  intro F b all one
  let w (i : I) (n : ℕ) := ⨆ j, F i (e j) ⊓ z j n
  have s (i : I) (j : J) : b ⊓ F i (e j) ≤ sameBits (z j) (w i) := by
    refine le_sameBits.mpr fun n => le_antisymm
      (le_inf inf_le_left (le_iSup_of_le j (inf_le_inf_right _ inf_le_right))) ?_
    unfold w
    rw [inf_iSup_eq]
    apply iSup_le
    intro k
    by_cases a : j = k
    · subst k
      exact le_inf inf_le_left (inf_le_right.trans inf_le_right)
    rw [← inf_assoc,one _ _ _ (fun x => a (e.injective x)),bot_inf_eq]
    exact bot_le
  have v := h.universal (oneReal ∘ w) b (fun i => oneReal_cut _ _)
  haveI : NoAtoms cantorHaar := fairLaw.diffuse
  apply d (RealFamily.union (oneReal ∘ w)) b
  · intro j
    rw [← inf_eq_left.mpr (all (e j)),inf_iSup_eq]
    exact iSup_mono fun i => s i j
  have u := v _ (CutTable.fixed_valid C cantorHaar)
  rwa [CutTable.fixed_bounds] at u

end

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
