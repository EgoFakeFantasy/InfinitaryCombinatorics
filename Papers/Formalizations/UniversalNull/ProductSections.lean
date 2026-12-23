import Formalizations.UniversalNull.SetForcing
import Formalizations.UniversalNull.BitAgreement
import InfinitaryCombinatorics.Forcing.ProductProjection

/-! # Read a product event on a rectangle -/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
universe u
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal

/-! Two side coordinates over the old Boolean algebra. An old
positive value stays positive below every pair of side conditions. -/
section
variable {C D : Type} [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]
    {S R : Type} [Preorder S] [Preorder R]

structure Boxes (C D S R : Type) [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]
    [Preorder S] [Preorder R] where
  emb : CompleteLatticeHom C D
  side : S → R → D
  mono : ∀ {s t : S} {r q : R}, s ≤ t → r ≤ q → side s r ≤ side t q
  pos : ∀ {a : C}, a ≠ ⊥ → ∀ s r, emb a ⊓ side s r ≠ ⊥
  dense : ∀ {x : D}, x ≠ ⊥ → ∃ s r, x ⊓ side s r ≠ ⊥
  refineBelow : ∀ {s r} {x : D}, x ≠ ⊥ → x ≤ side s r →
    ∃ a : C, a ≠ ⊥ ∧ ∃ t ≤ s, ∃ q ≤ r, emb a ⊓ side t q ≤ x

set_option maxHeartbeats 1200000 in
private theorem product_refinement {P Q : Type} [Preorder P] [Preorder Q]
    [Nonempty P] [Nonempty Q] {b : Q} {x : Completion (P × Q)}
    (h : x ≠ ⊥) (k : x ≤ (Product.snd P Q).embed (cone b)) :
    ∃ p : P, ∃ a ≤ b, (Product.fst P Q).embed (cone p) ⊓
      (Product.snd P Q).embed (cone a) ≤ x := by
  obtain ⟨_,⟨z,rfl⟩,l⟩ := cone_dense.2 x h
  have c : cone z.2 ≤ cone b := (Product.snd P Q).cone_embed.mp (l.trans k)
  have ok : Compatible z.2 b :=
    cone_compat.mp (fun e => cone_pos z.2 (bot_unique ((le_inf le_rfl c).trans_eq e)))
  obtain ⟨y,u,v⟩ := ok
  have d : (z.1,y) ≤ z := ⟨le_rfl,u⟩
  exact ⟨z.1,y,v,(Product.rectangle z.1 y).le.trans ((cone_mono d).trans l)⟩

def productBoxes (P S R : Type) [Preorder P] [Preorder S] [Preorder R]
    [Nonempty P] [Nonempty S] [Nonempty R] :
    Boxes (Completion P) (Completion (P × S × R)) S R where
  emb := (Product.fst P (S × R)).embed
  side s r := (Product.snd P (S × R)).embed (cone (s,r))
  mono := by
    intro s t r q h k
    exact OrderHomClass.mono _ (cone_mono (show (s,r) ≤ (t,q) from ⟨h,k⟩))
  pos := fun h s r => Product.independent h (cone_pos (s,r))
  dense := by
    intro x h
    obtain ⟨_,⟨⟨p,s,r⟩,rfl⟩,l⟩ := cone_dense.2 _ h
    exact ⟨s,r,fun e => cone_pos (p,s,r) (bot_unique
      ((le_inf l ((Product.snd P (S × R)).cone_embed.mpr le_rfl)).trans_eq e))⟩
  refineBelow := by
    intro s r x h k
    obtain ⟨p,⟨t,q⟩,v,l⟩ := product_refinement (P := P) (Q := S × R) (b := (s,r)) h k
    exact ⟨cone p,cone_pos p,t,v.1,q,v.2,l⟩

end

/-! Products reflect all order comparisons of old Boolean values
on nonzero rectangles. The lower section is the right adjoint for
restriction to a fixed pair of side conditions. -/
section
variable {C D : Type} [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]
    {S R : Type} [Preorder S] [Preorder R]
variable (f : Boxes C D S R) {a b : C} {t u : S} {r l : R} {x y : D}

def Boxes.rect (c : C) (t : S) (r : R) := f.emb c ⊓ f.side t r

theorem Boxes.step (h : a ≤ b) (k : t ≤ u) (m : r ≤ l) :
    f.rect a t r ≤ f.rect b u l :=
  inf_le_inf (OrderHomClass.mono _ h) (f.mono k m)

theorem Boxes.refine (h : x ≠ ⊥) (k : x ≤ f.rect a t r) :
    ∃ b ≤ a, b ≠ ⊥ ∧ ∃ u ≤ t, ∃ l ≤ r, f.rect b u l ≤ x := by
  obtain ⟨b,m,u,p,l,q,w⟩ := f.refineBelow h (k.trans inf_le_right)
  have d := w.trans (k.trans inf_le_left)
  refine ⟨b,?_,m,u,p,l,q,w⟩
  rw [← disjoint_compl_right_iff,disjoint_iff]
  by_contra z
  apply f.pos z u l
  rw [InfHomClass.map_inf,map_compl',inf_right_comm]
  exact disjoint_iff.mp (disjoint_compl_right_iff.mpr d)

theorem Boxes.reflect (t : S) (r : R) : f.rect a t r ≤ f.emb b ↔ a ≤ b := by
  refine ⟨fun h => ?_,fun h => inf_le_left.trans (OrderHomClass.mono _ h)⟩
  rw [← disjoint_compl_right_iff,disjoint_iff]
  by_contra z
  apply f.pos z t r
  rw [InfHomClass.map_inf,map_compl',inf_right_comm]
  exact disjoint_iff.mp (disjoint_compl_right_iff.mpr h)

theorem Boxes.find (h : x ≠ ⊥) :
    ∃ a : C, a ≠ ⊥ ∧ ∃ t r, f.rect a t r ≤ x := by
  obtain ⟨t,r,m⟩ := f.dense h
  obtain ⟨a,n,u,_,l,_,e⟩ := f.refineBelow m inf_le_right
  exact ⟨a,n,u,l,e.trans inf_le_left⟩

theorem Boxes.add_base (a b : C) (t : S) (r : R) :
    f.rect (a ⊓ b) t r = f.rect a t r ⊓ f.emb b := by
  unfold rect
  rw [InfHomClass.map_inf,inf_right_comm]

def Boxes.below (t : S) (r : R) (x : D) := ⨆ a : {a : C // f.rect a t r ≤ x}, a.val

theorem Boxes.below_spec (t : S) (r : R) (x : D) :
    f.rect (f.below t r x) t r ≤ x := by
  unfold rect below
  rw [_root_.map_iSup,iSup_inf_eq]
  exact iSup_le fun a => a.property

theorem Boxes.le_below : a ≤ f.below t r x ↔ f.rect a t r ≤ x :=
  ⟨fun h => (f.step h le_rfl le_rfl).trans (f.below_spec t r x),
    fun h => le_iSup (fun a : {a : C // f.rect a t r ≤ x} => a.val) ⟨a,h⟩⟩

theorem Boxes.below_mono (h : t ≤ u) (k : r ≤ l) (e : x ≤ y) :
    f.below u l x ≤ f.below t r y :=
  f.le_below.mpr ((f.step le_rfl h k).trans ((f.below_spec u l x).trans e))

end

/-! The equations used to read names only have to hold on the
chosen rectangle. Their right sides are old Boolean values. -/
section
variable {C D : Type} [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]
    {S R : Type} [Preorder S] [Preorder R]
variable (f : Boxes C D S R) {a b : C} {t u : S} {r l : R} {x y : D}

def Boxes.Local (c : C) (s : S) (r : R) (x : D) (a : C) :=
  f.rect c s r ⊓ x = f.rect c s r ⊓ f.emb a

variable {f} {c d : C} {J : Type*}

theorem Boxes.Local.narrow (h : f.Local c t r x a) (k : f.rect d u l ≤ f.rect c t r) :
    f.Local d u l x a := by
  unfold Local at *
  rw [← inf_eq_left.mpr k,inf_assoc,h,← inf_assoc,inf_eq_left.mpr k]

theorem Boxes.Local.true_of (h : f.Local c t r x a) (k : f.rect c t r ≤ x) :
    c ≤ a :=
  (f.reflect t r).mp ((inf_eq_left.mpr k).ge.trans (h.le.trans inf_le_right))

theorem Boxes.Local.compl (h : f.Local c t r x a) : f.Local c t r xᶜ aᶜ := by
  unfold Local at *
  rw [map_compl']
  exact agree_compl h

theorem Boxes.Local.inf (h : f.Local c t r x a) (k : f.Local c t r y b) :
    f.Local c t r (x ⊓ y) (a ⊓ b) := by
  unfold Local at *
  rw [InfHomClass.map_inf,← inf_assoc,h,inf_right_comm,k,inf_right_comm,inf_assoc]

theorem Boxes.Local.sup (h : f.Local c t r x a) (k : f.Local c t r y b) :
    f.Local c t r (x ⊔ y) (a ⊔ b) := by
  unfold Local at *
  rw [SupHomClass.map_sup,inf_sup_left,h,k,inf_sup_left]

theorem Boxes.Local.iSup {X : J → D} {A : J → C} (h : ∀ j, f.Local c t r (X j) (A j)) :
    f.Local c t r (⨆ j, X j) (⨆ j, A j) := by
  unfold Local at *
  rw [_root_.map_iSup,inf_iSup_eq,inf_iSup_eq]
  exact iSup_congr h

theorem Boxes.Local.iInf {X : J → D} {A : J → C} (h : ∀ j, f.Local c t r (X j) (A j)) :
    f.Local c t r (⨅ j, X j) (⨅ j, A j) := by
  have k := (Boxes.Local.iSup fun j => (h j).compl).compl
  simpa only [compl_iSup,compl_compl] using k

theorem Boxes.Local.compare (h : f.Local c t r x a) (k : f.Local c t r y b)
    (e : f.rect c t r ⊓ x ≤ y) : c ⊓ a ≤ b := by
  apply (f.reflect t r).mp
  rw [f.add_base,← h]
  exact (le_inf inf_le_left e).trans (k.le.trans inf_le_right)

theorem Boxes.Local.lift (h : f.Local c t r x a) (k : f.Local c t r y b)
    (e : c ⊓ a ≤ b) : f.rect c t r ⊓ x ≤ y := by
  rw [show f.rect c t r ⊓ x = _ from h,← f.add_base]
  exact (le_inf (f.step inf_le_left le_rfl le_rfl) ((f.reflect _ _).mpr e)).trans
    (k.ge.trans inf_le_right)

end

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
