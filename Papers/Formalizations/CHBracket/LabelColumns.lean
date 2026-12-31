import Formalizations.CHBracket.TransferActual
import Formalizations.CHBracket.ReflectInside
import Formalizations.CHBracket.ClauseIndex
import Formalizations.CHBracket.ClauseSelection

/-!
# The same labeling for reflection and for the finite transfer argument
-/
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
open Axiomatization
variable {F β : M.Domain}
open Palette Cuts.Reflection
variable {N K : M.Domain} {D X' : t.T.M₀.X.Domain}
    {Z : A.N.Domain}

theorem column_label (X : t.T.M₀.X.Domain) (m : M.mem r A.length)
    (v : ∀ p, t.T.first.Has p →
      (Cell_d (S := M) (t.T.A.j X).val A.length r r p ↔ M.mem p Y)) :
    ∃ B, Label (t := t) Y B ∧ A.N.MemberSubset B (A.e A.length) ∧
      ∀ i, A.N.mem i (A.e A.length) →
        (A.N.mem i B ↔ LabelAt_d (S := A.N) P.G (A.e X.val) i (A.e r)) := by
  obtain ⟨F,t',h⟩ := t.T.columns X m
  obtain ⟨B,k⟩ := P.filter.preimage F.val
  refine ⟨B,⟨F,fun _ a => (h _ a).trans (v _ a),fun i => (k i).trans ?_⟩,?_,?_⟩
  · exact exists_congr fun x => and_congr_left fun _ => exists_congr fun _ => and_comm
  · intro i l
    obtain ⟨x,⟨p,q,_⟩,rfl⟩ := (k _).mp l
    exact A.mem_iff.mpr (((t' x p).mp q).1)
  intro i a
  obtain ⟨x,c,rfl⟩ := (A.map.full _ _).mp a
  rw [k.read]
  constructor
  · rintro ⟨p,q,g⟩
    exact ⟨_,P.filter.read.mpr g,A.cell_iff.mp (((t' x p).mp q).2.2)⟩
  rintro ⟨p,g,q⟩
  obtain ⟨u,j,rfl⟩ := (P.filter _).mp g
  exact ⟨u,(t' _ _).mpr ⟨c,(t.gen.proper _ j).1,A.cell_iff.mpr q⟩,j⟩

def Family (Y : M.Domain) (X : t.T.M₀.X.Domain) :=
  ∀ r p, M.mem r A.length → t.T.first.Has p →
    (Cell_d (S := M) (t.T.A.j X).val A.length r r p ↔ Rd_entry_d r p Y)

theorem column (X : t.T.M₀.X.Domain) (f : Family (t := t) Y X) (m : M.mem r A.length)
    (v : M.mem Y t.T.A.U) :
    ∃ R B, M.mem R t.T.A.U ∧
      (∀ p, t.T.first.Has p → (M.mem p R ↔ Rd_entry_d r p Y)) ∧
      Label (t := t) R B ∧ A.N.MemberSubset B (A.e A.length) ∧
      ∀ i, A.N.mem i (A.e A.length) →
        (A.N.mem i B ↔ LabelAt_d (S := A.N) P.G (A.e X.val) i (A.e r)) := by
  have ext : Extensional t.T.M₁.X := t.T.M₁.ext
  have sep : Sep_schema_d t.T.M₁.X := t.T.M₁.separation
  let W : t.T.M₁.X.Domain := ⟨Y,v⟩
  let D : t.T.M₁.X.Domain := t.T.A.j t.T.B
  let a : t.T.M₁.X.Domain := ⟨r,t.T.A.tr _ t.T.A.contains _ m⟩
  obtainₛ R, b := ⟪p ∈ D | Rd_entry_d(a,p,W)⟫ via sep
  have read (p) (h : t.T.first.Has p) : M.mem p R.val ↔ Rd_entry_d r p Y := by
    let x : t.T.M₁.X.Domain := ⟨p,t.T.M₁.down D.property h⟩
    exact (b x).trans ((and_iff_right h).trans (t.T.M₁.entry a x W))
  obtain ⟨B,l⟩ := P.column_label X m (Y := R.val)
    (fun p h => (f _ p m h).trans (read p h).symm)
  exact ⟨_,B,R.property,read,l⟩

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
