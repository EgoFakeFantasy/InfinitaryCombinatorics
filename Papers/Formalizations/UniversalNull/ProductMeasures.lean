import Formalizations.UniversalNull.NullValues
import Formalizations.UniversalNull.SmallIntersection
import Formalizations.UniversalNull.SimultaneousReading

/-! # Transport probability tables and open covers on a rectangle -/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
universe u
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal

/-! Nullity for one fixed valid table is local. Use the Boolean
value of the open-cover formula so all the local codes can vary. -/
section
variable {C D : Type} [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]
    {S R : Type} [Preorder S] [Preorder R]

theorem RealFamily.null_dense {X : RealFamily C} {A : CutTable C} (h : A.Valid ⊤)
    {a : C} (dense : ∀ b ≤ a, b ≠ ⊥ → ∃ c ≤ b, c ≠ ⊥ ∧ X.NullAt A.bounds c) :
    X.NullAt A.bounds a := by
  have law (v : C) : X.NullAt A.bounds v ↔
      v ≤ valOf (fun U => U.outer (U.proj A.write) (U.proj X.archive)) := by
    rw [← (outer_visible _ _).under,outer_levels,CutTable.read_write]
    exact RealFamily.null_iff_levels h.diffuse
  rw [law,← disjoint_compl_right_iff,disjoint_iff]
  by_contra t
  obtain ⟨c,l,k,d⟩ := dense _ inf_le_left t
  exact k (bot_unique ((le_inf ((law _).mp d) (l.trans inf_le_right)).trans inf_compl_eq_bot.le))

theorem onto_indices {I J : Type} [Nonempty I] (h : #I ≤ #J) :
    ∃ f : J → I, Function.Surjective f := by
  obtain ⟨e⟩ := (show Nonempty (I ↪ J) from h)
  exact ⟨Function.invFun e,Function.invFun_surjective e.injective⟩

theorem set_covered_at {I J : Type} [Nonempty I] [Nonempty J]
    (m : #I ≤ #CoverIndex) (n : #J ≤ 𝔠)
    {X : I → RealFamily SetAlgebra} {Y : J → RealFamily SetAlgebra} {b : SetAlgebra}
    {A : CutTable SetAlgebra} (d : A.Valid ⊤)
    (u : ∀ i, (X i).CutNull b) (k : ∀ i, (Y i).NullAt A.bounds b)
    (h : ∀ y, b ⊓ (RealFamily.union Y).val y ≤ (RealFamily.union X).val y) :
    (RealFamily.union Y).NullAt A.bounds b := by
  let e := codedCompletion fairLaw SetOrder
  obtain ⟨g,l⟩ := onto_indices (J := Label.{0}) (n.trans_eq label_size.symm)
  have s := CutTable.rename_valid e.symm d
  have z := (small_wide fairLaw).covered_null (small_enough fairLaw) (m.trans_eq cover_size)
    (X := fun i => (X i).rename e.symm)
    (Y := fun j => ((Y ∘ g) j).rename e.symm)
    (B := e.symm b) s.diffuse (fun i => RealFamily.rename_cut e.symm (u i))
    (fun j => RealFamily.rename_null e.symm d (k (g j))) (by
      intro y
      rw [← RealFamily.rename_union,← RealFamily.rename_union,RealFamily.union_comp _ l]
      exact (InfHomClass.map_inf e.symm _ _).ge.trans (e.symm.monotone (h (e ∘ y))))
  rw [← RealFamily.rename_union,RealFamily.union_comp _ l] at z
  have w := RealFamily.rename_null e s z
  have inv : ((RealFamily.union Y).rename e.symm).rename e = RealFamily.union Y :=
    RealFamily.rename_inv e.symm _
  have eq : (A.rename e.symm).rename e = A := CutTable.rename_inv e.symm _
  rwa [inv,eq,e.apply_symm_apply] at w

end

/-! Lower sections of arbitrary sets of reals. A restriction
puts no descriptive-set-theoretic hypothesis on the set itself. -/
section
variable {C D : Type} [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]
    {S R : Type} [Preorder S] [Preorder R]
variable (f : Boxes C D S R) {a b : C} {t u : S} {r l : R} {x y : D}

def Boxes.partAt (t : S) (r : R) (X : RealFamily D) : RealFamily C where
  val w := f.below t r (X.val (f.emb ∘ w))
  change w z := by
    apply f.le_below.mpr
    rw [inf_comm,f.add_base,sameBits_map,inf_comm]
    exact (inf_le_inf_left _ (f.below_spec t r _)).trans (X.change _ _)

theorem Boxes.part_member (X : RealFamily D) (z : ℕ → C) :
    a ≤ (f.partAt t r X).val z ↔ f.rect a t r ≤ X.val (f.emb ∘ z) :=
  f.le_below

theorem Boxes.Uniform.pick {f : Boxes C D S R} (h : f.Uniform)
    (w : ℕ → D) (k : x ≠ ⊥) (e : x ≤ f.rect a t r) :
    ∃ b ≤ a, b ≠ ⊥ ∧ ∃ u ≤ t, ∃ l ≤ r, ∃ z : ℕ → C,
      f.rect b u l ≤ x ∧ f.rect b u l ≤ sameBits w (f.emb ∘ z) := by
  obtain ⟨c,i,n,v,j,p,m,d⟩ := f.refine k e
  obtain ⟨b,g,o,u,y,l,q,z,s⟩ := h.read w n v p
  exact ⟨b,g.trans i,o,u,y.trans j,l,q.trans m,z,(f.step g y q).trans d,le_sameBits.mpr s⟩

theorem Boxes.Uniform.detect {f : Boxes C D S R} (h : f.Uniform)
    {X Y : RealFamily D} (k : ∀ b ≤ a, b ≠ ⊥ → ∀ u ≤ t, ∀ l ≤ r,
      ∀ w, b ≤ (f.partAt u l X).val w → f.rect b u l ≤ Y.val (f.emb ∘ w)) :
    ∀ z, f.rect a t r ⊓ X.val z ≤ Y.val z := by
  intro z
  rw [← disjoint_compl_right_iff,disjoint_iff]
  by_contra bad
  obtain ⟨b,e,o,u,g,l,d,w,m,j⟩ := h.pick z bad (inf_le_left.trans inf_le_left)
  have i := k b e o u g l d w ((f.part_member X w).mpr
    ((le_inf j (m.trans (inf_le_left.trans inf_le_right))).trans (X.change _ _)))
  have flip : f.rect b u l ≤ sameBits (f.emb ∘ w) z :=
    le_sameBits.mpr fun n => (le_sameBits.mp j n).symm
  exact f.pos o u l (bot_unique ((le_inf ((le_inf flip i).trans (Y.change _ _))
    (m.trans inf_le_right)).trans inf_compl_eq_bot.le))

end

/-! Read a new probability through its countably many rational
comparisons. Validity descends on the old piece because this particular
residual assertion has a Boolean representative. -/
section
variable {C D : Type} [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]
    {S R : Type} [Preorder S] [Preorder R]
variable (f : Boxes C D S R) {a b : C} {t u : S} {r l : R} {x y : D}

def Boxes.pushLaw (A : CutTable C) : CutTable D :=
  ⟨fun W q => f.emb (A.val W q)⟩

theorem Boxes.push_valid {A : CutTable C} (h : A.Valid ⊤) :
    (f.pushLaw A).Valid ⊤ := by
  filter_upwards [(residual_pull f.emb.toBoundedLatticeHom _ (Relative.proj_gc f.emb)).eventually h]
    with x m _
  exact m (by simp)

def Boxes.LawAt (a : C) (t : S) (r : R) (T : CutTable D) (A : CutTable C) :=
  ∀ W q, f.Local a t r (T.val W q) (A.val W q)

variable {f} {T : CutTable D} {A : CutTable C}

theorem Boxes.LawAt.valid (e : f.LawAt a t r T A) (h : T.Valid ⊤) : A.Valid a := by
  obtain ⟨b,_,m⟩ := probability_read A.write
  rw [CutTable.read_write] at m
  have l : a ≤ b := by
    apply (f.reflect t r).mp
    apply (trace_residual_le _ _).mp
    filter_upwards [(residual_pull f.emb.toBoundedLatticeHom _ (Relative.proj_gc f.emb)).eventually m,h]
      with w k d u
    apply k.mpr
    have eq : A.profile (stonePull f.emb.toBoundedLatticeHom w) = T.profile w := by
      funext W q
      have z := congrArg w (show f.rect a t r ⊓ T.val W q =
        f.rect a t r ⊓ f.emb (A.val W q) from e W q)
      rw [InfHomClass.map_inf,InfHomClass.map_inf] at z
      change w (f.emb (A.val W q)) = w (T.val W q)
      exact propext ⟨fun j => (show w _ ∧ w _ from Eq.mpr z ⟨u,j⟩).2,
        fun j => (show w _ ∧ w _ from Eq.mp z ⟨u,j⟩).2⟩
    rw [eq]
    exact d (by simp)
  filter_upwards [m,(trace_residual_le _ _).mpr l] with w k d u
  exact k.mp (d u)

theorem Boxes.LawAt.narrow (e : f.LawAt a t r T A) (k : f.rect b u l ≤ f.rect a t r) :
    f.LawAt b u l T A :=
  fun i j => (e i j).narrow k

theorem Boxes.Uniform.read_law (h : f.Uniform) (v : T.Valid ⊤) (n : a ≠ ⊥) (t : S) (r : R) :
    ∃ b ≤ a, b ≠ ⊥ ∧ ∃ u ≤ t, ∃ l ≤ r, ∃ A : CutTable C, A.Valid ⊤ ∧ f.LawAt b u l T A := by
  letI := countable_windows
  obtain ⟨b,k,m,u,p,l,q,w,e⟩ := h.read (fun j : Window × ℚ => T.val j.1 j.2) n t r
  let H : CutTable C := ⟨Function.curry w⟩
  have d : f.LawAt b u l T H := fun W z => e (W,z)
  obtain ⟨A,a',eq⟩ := H.patch (d.valid v)
  refine ⟨b,k,m,u,p,l,q,A,a',fun W z => ?_⟩
  unfold Local
  rw [← f.add_base,eq, f.add_base]
  exact d W z

end

/-! A row can be read above the side conditions where it will
be used. In particular the old set of reals being covered may be
specified as a union over many subsequent refinements. -/
section
variable {C D : Type} [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]
    {S R : Type} [Preorder S] [Preorder R]
variable (f : Boxes C D S R) {a b : C} {t u : S} {r l : R} {x y : D}

def Boxes.ReadRow (a : C) (t : S) (r : R) (Y : Window → D) (Z : Window → C) :=
  ∀ W, f.Local a t r (Y W) (Z W)

variable {f} {T : CutTable D} {A : CutTable C} {Y : Window → D} {Z : Window → C}
    {j : ℕ} {X : RealFamily D} {B : RealFamily C}

theorem Boxes.ReadRow.hit (e : f.ReadRow a t r Y Z) (w : ℕ → C) :
    f.Local a t r (rowHit Y (f.emb ∘ w)) (rowHit Z w) := by
  apply Boxes.Local.iSup
  intro W
  apply (e W).inf
  rw [← inWindow_up]
  rfl

theorem Boxes.ReadRow.level (e : f.ReadRow a t r Y Z)
    (d : f.LawAt a t r T A) (k : f.rect a t r ≤ x) (h : OpenLevel X T.bounds x j Y)
    (c : ∀ w, a ⊓ B.val w ≤ rowHit Z w) :
    OpenLevel B A.bounds a j Z := by
  refine ⟨(e _).true_of (k.trans h.empty),fun W V => ?_,fun W => ?_,c⟩
  · rw [inf_assoc]
    refine ((e W).inf (e V)).compare (e _) ?_
    rw [← inf_assoc]
    exact (inf_le_inf_right _ (inf_le_inf_right _ k)).trans (h.join W V)
  exact (e W).compare (d W (precision j)) ((inf_le_inf_right _ k).trans (h.small W))

theorem Boxes.ReadRow.cover (e : f.ReadRow a t r Y Z) (k : f.rect a t r ≤ x)
    {m : WindowBound D} (h : OpenLevel X m x j Y)
    (p : u ≤ t) (q : r ≤ l) (w : ℕ → C) :
    a ⊓ (f.partAt u l X).val w ≤ rowHit Z w := by
  have sub := f.step (a := a) le_rfl p (le_rfl : r ≤ r)
  apply (f.reflect u r).mp
  have le : f.rect (a ⊓ (f.partAt u l X).val w) u r ≤ f.rect a u r :=
    f.step inf_le_left le_rfl le_rfl
  have mem : f.rect (a ⊓ (f.partAt u l X).val w) u r ≤ X.val (f.emb ∘ w) :=
    (f.step inf_le_right le_rfl q).trans ((f.part_member X w).mp le_rfl)
  have z := (le_inf (le.trans (sub.trans k)) mem).trans (h.cover (f.emb ∘ w))
  exact (le_inf le z).trans (((e.hit w).narrow sub).le.trans inf_le_right)

end

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
