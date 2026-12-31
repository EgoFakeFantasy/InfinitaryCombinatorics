import Formalizations.CHBracket.ColumnSeparation
import Formalizations.CHBracket.OpenColumns

/-!
# Reflecting disjointness together with the positive open tests
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Cuts
variable {w κ : S.Domain}
namespace Reading

set_predicate Together_d / together_m (Q R Z r s) in S :=
  ⟪∃ p ∈ Q, InOpen_d(Q,R,Z,r,p) ∧ InOpen_d(Q,R,Z,s,p)⟫

set_predicate Separates_d / separates_m (U D Q R Z L) in S :=
  ⟪∀ r ∈ U, ∀ s ∈ U, ¬ Together_d(Q,R,Z,r,s) →
    ∃ W ∈ D, ∀ i ∈ W, rd_entry0_sat_l(i,r,L) → ¬ rd_entry0_sat_l(i,s,L)⟫

end Reading
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}
open CountableModels CountableModels.SetForcing Constructible.Universe
variable {M : Structure.{1}}
open Cubical.Ramsey.Relative Cubical.Ramsey.Relative.Alternating
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

namespace Mixed
variable (A : Mixed M)
open Cuts YesMetaZFC.SetTheory.InnerModel

namespace Setup
variable {A : Mixed M} {d : M.Domain} {c : A.N.Domain} (t : A.Setup d c)
open Independent

namespace Product
variable {t : A.Setup d c} (P : t.Product)
variable {p q B U V H W : A.N.Domain} {r s x y z a b i j X Y : M.Domain}
open Axiomatization Palette Cuts.Reflection Cuts.Reading
variable {D : t.T.M₀.X.Domain} {Z J : A.N.Domain}

theorem column_open (g : P.Columns H Y D)
    (ref : Refines_d (S := A.N) (A.e A.length) P.Q (A.e t.T.first.R) Z (A.e Y))
    (m : M.mem r A.length) (h : P.L.Tail t.G x)
    (k : Cuts.Reflection.Hit_d (S := M) t.T.first.B t.T.first.R (t.T.A.j D).val A.length r x) :
    InOpen_d (S := A.N) P.Q (A.e t.T.first.R) Z (A.e r) (A.e x) := by
  obtain ⟨y,b,l,u⟩ := k
  have j := P.tail.read.mpr (P.L.one.upward t.gen h b l)
  obtain ⟨z,e,n,v⟩ := (ref _ (A.mem_iff.mpr m) _ j).1
    ((P.recovered g _ _ (A.mem_iff.mpr m) j).mp (A.cell_iff.mp u))
  exact ⟨z,e,n,P.sq.factors.2.1 _ (P.tail.read.mpr h) _ j _ e (A.entry_iff.mp l) v⟩

theorem actual_mark (o : Marked_d (S := A.N) (A.e A.length) P.G (A.e D.val) J)
    (l : M.mem i A.length) (m : M.mem r A.length)
    (e : Rd_entry_d (A.e i) (A.e r) J) : ∃ p, t.G p ∧ Cell_d (S := M) D.val i r r p := by
  obtain ⟨p,v,c⟩ := (o _ (A.mem_iff.mpr l) _ (A.mem_iff.mpr m)).mp e
  obtain ⟨x,b,rfl⟩ := (P.filter _).mp v
  exact ⟨x,b,A.cell_iff.mpr c⟩

theorem separates (g : P.Columns H Y D)
    (ref : Refines_d (S := A.N) (A.e A.length) P.Q (A.e t.T.first.R) Z (A.e Y))
    (o : Marked_d (S := A.N) (A.e A.length) P.G (A.e D.val) J) :
    Separates_d (S := A.N) (A.e A.length) (A.e t.T.W.D) P.Q (A.e t.T.first.R) Z J := by
  intro r m' s n' bad
  obtain ⟨r,m,rfl⟩ := (A.map.full _ _).mp m'
  obtain ⟨s,n,rfl⟩ := (A.map.full _ _).mp n'
  obtain ⟨W,w,h⟩ := P.L.separate (X := D) t.gen m n (fun x k e f =>
    bad ⟨_,P.tail.read.mpr k,P.column_open g ref m k e,P.column_open g ref n k f⟩)
  refine ⟨_,A.mem_iff.mpr w,?_⟩
  intro i j' u v
  obtain ⟨i,j,rfl⟩ := (A.map.full _ _).mp j'
  have l := (t.T.W.internal _ w).2 _ j
  exact h i j (P.actual_mark o l m u) (P.actual_mark o l n v)

theorem separated_of_refinement (cl : t.Ranked) (h : P.Graph H)
    (y : M.mem Y t.T.A.U) (ref : Refines_d (S := A.N) (A.e A.length) P.Q
      (A.e t.T.first.R) Z (A.e Y)) :
    ∃ J, P.OpenColumns H Z J ∧
      Separates_d (S := A.N) (A.e A.length) (A.e t.T.W.D) P.Q (A.e t.T.first.R) Z J := by
  obtain ⟨D,g⟩ := P.columns_ranked cl h y
  obtain ⟨J,l⟩ := marking A.map.zfc (A.e A.length) P.G (A.e D.val)
  refine ⟨J,⟨Cuts.Reading.reflect P.sq.factors A.regular.1.1.transitive
    t.measure_values ref (P.recovered g) l g.2.1,?_⟩,P.separates g ref l⟩
  intro r m
  obtain ⟨X,B,_,f,u,w,v'⟩ := g.2.2 _ m
  exact ⟨X,B,u,fun _ h' => (w _ h').trans (l _ h' _ (A.mem_iff.mpr m)).symm,
    fun _ _ => P.rectangle ref m f,v'⟩

theorem separated_columns (cl : t.Closed) (h : P.Graph H)
    (b : Basic_d (S := A.N) (A.e A.length) P.Q Z) (v : A.SmallFamily Z) :
    ∃ J, P.OpenColumns H Z J ∧
      Separates_d (S := A.N) (A.e A.length) (A.e t.T.W.D) P.Q (A.e t.T.first.R) Z J := by
  obtain ⟨Y,y,ref⟩ := P.generators cl b v
  exact P.separated_of_refinement cl.ranked h y ref

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
