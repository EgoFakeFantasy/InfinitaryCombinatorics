import Formalizations.CHBracket.ObjectStatement

/-!
# Boolean codes for arbitrary internal edge relations

The two ordered pairs are Kuratowski pairs. The equality of the
entry weights holds for all Boolean points at once.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

variable {B : Type} [CompleteBooleanAlgebra B] {I : Type}

def triple (x y n : Name B) := ordered (ordered x y) n

def onEdge (R x y n : Name B) := Name.mem (triple x y n) R

theorem edge_read (R x y n : Name B) :
    Boolean.Reads (onEdge R x y n)
      (fun U => Edge_d U.pairs (U.proj R) (U.proj x) (U.proj y) (U.proj n)) := by
  intro U
  change U.holds (Name.mem _ _) ↔ _
  rw [← U.mem]
  constructor
  · exact fun e => ⟨_,U.ordered_code x y,_,U.ordered_code (ordered x y) n,e⟩
  rintro ⟨r,hr,t,ht,mem⟩
  have e := U.pairs.unique hr (U.ordered_code x y)
  subst r
  have e' := U.pairs.unique ht (U.ordered_code (ordered x y) n)
  subst t
  exact mem

theorem eq_read (x y : Name B) :
    Boolean.Reads (Name.eqv x y) (fun U => U.proj x = U.proj y) :=
  fun U => (U.eq x y).symm

def table (a : I → Name B) (v : I → I → ℕ → B) : Name B :=
  .mk (I × I × ℕ) (fun e => triple (a e.1) (a e.2.1) (num e.2.2))
    (fun e => v e.1 e.2.1 e.2.2)

def Separated (a : I → Name B) : Prop :=
  ∀ V : Point B, Function.Injective (fun i => V.proj (a i))

theorem ordered_inj (U : Point B) (x y z t : Name B)
    (e : U.proj (ordered x y) = U.proj (ordered z t)) :
    U.proj x = U.proj z ∧ U.proj y = U.proj t :=
  U.pairs.injective (U.ordered_code x y) (e.symm ▸ U.ordered_code z t)

theorem table_edge {a : I → Name B} (sep : Separated a)
    (v : I → I → ℕ → B) (i j : I) (k : ℕ) :
    onEdge (table a v) (a i) (a j) (num k) = v i j k := by
  change (⨆ e : I × I × ℕ, v e.1 e.2.1 e.2.2 ⊓
    Name.eqv (triple (a i) (a j) (num k))
      (triple (a e.1) (a e.2.1) (num e.2.2))) = _
  refine le_antisymm (iSup_le fun e => le_of_points fun U he => ?_)
    (le_iSup_of_le (i,j,k) (by simp))
  rw [U.inf,← U.eq] at he
  obtain ⟨eq,en⟩ := ordered_inj U _ _ _ _ he.2
  obtain ⟨ei,ej⟩ := ordered_inj U _ _ _ _ eq
  rw [sep U ei,sep U ej,U.num_injective en]
  exact he.1

theorem separated_ord (o : Ordinal.{0}) : Separated (B := B) (predecessors o) :=
  fun U _ _ h => Ordinal.ToType.mk.symm.injective (Subtype.ext (U.ord_injective h))

theorem name_ne {a : I → Name B} (sep : Separated a) {i j : I} (ne : i ≠ j) :
    Name.eqv (a i) (a j) = ⊥ :=
  bot_unique (le_of_points fun U h => (ne (sep U ((U.eq _ _).mpr h))).elim)

def colorAt (R x y : Name B) : B :=
  (⨆ k, onEdge R x y (num k)) ⊓
    (⨅ k, onEdge R x y (num k) ⇨ onEdge R y x (num k)) ⊓
    (⨅ k, ⨅ l, onEdge R x y (num k) ⇨ onEdge R x y (num l) ⇨ Name.eqv (num k) (num l))

def Assigned (U : Point B) (R x y : U.model.Domain) : Prop :=
  (∃ n, U.model.mem n (U.proj naturals) ∧ Edge_d U.pairs R x y n) ∧
  (∀ n, U.model.mem n (U.proj naturals) → Edge_d U.pairs R x y n → Edge_d U.pairs R y x n) ∧
  ∀ n, U.model.mem n (U.proj naturals) → ∀ m, U.model.mem m (U.proj naturals) →
    Edge_d U.pairs R x y n → Edge_d U.pairs R x y m → n = m

theorem assigned_read (R x y : Name B) : Boolean.Reads (colorAt R x y)
    (fun U => Assigned U (U.proj R) (U.proj x) (U.proj y)) := by
  have total := Reads.someOf num (p := onEdge R x y)
    (R := fun U n => Edge_d U.pairs (U.proj R) (U.proj x) (U.proj y) n) (edge_read _ _ _)
  have sym := Reads.allOf num (p := fun n => onEdge R x y n ⇨ onEdge R y x n)
    (R := fun U n => Edge_d U.pairs (U.proj R) (U.proj x) (U.proj y) n →
      Edge_d U.pairs (U.proj R) (U.proj y) (U.proj x) n)
    (fun n => (edge_read _ _ _ n).imp (edge_read _ _ _ n))
  have unique := Reads.allOf num (p := fun n => ⨅ m,
      onEdge R x y n ⇨ onEdge R x y (num m) ⇨ Name.eqv n (num m))
    (R := fun U n => ∀ m, U.model.mem m (U.proj naturals) →
      Edge_d U.pairs (U.proj R) (U.proj x) (U.proj y) n →
      Edge_d U.pairs (U.proj R) (U.proj x) (U.proj y) m → n = m) fun n =>
    Reads.allOf num (p := fun m => onEdge R x y n ⇨ onEdge R x y m ⇨ Name.eqv n m)
      (R := fun U m => Edge_d U.pairs (U.proj R) (U.proj x) (U.proj y) (U.proj n) →
        Edge_d U.pairs (U.proj R) (U.proj x) (U.proj y) m → U.proj n = m)
      (fun m => (edge_read _ _ _ n).imp ((edge_read _ _ _ m).imp (eq_read n m)))
  rw [colorAt,inf_assoc]
  exact total.conj (sym.conj unique)

theorem paint_read (a : I → Name B) (R : Name B) :
    Boolean.Reads (⨅ i, ⨅ j, colorAt R (a i) (a j))
      (fun U => Paint_d U.pairs (U.proj naturals) (U.proj (family a)) (U.proj R)) :=
  Reads.allOf a (p := fun x => ⨅ j, colorAt R x (a j)) (R := fun U x =>
    ∀ y, U.model.mem y (U.proj (family a)) → Assigned U (U.proj R) x y) fun x =>
      Reads.allOf a (p := colorAt R x)
        (R := fun U y => Assigned U (U.proj R) (U.proj x) y) (assigned_read _ _)

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
