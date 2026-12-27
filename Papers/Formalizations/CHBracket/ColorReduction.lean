import Formalizations.CHBracket.MixedPalette

/-!
# A remaining vertex selection problem

The prospective set or its enumeration has to belong to the actual
extension. The edge test in this reduction uses only the normalized
table and its image generic. The proof goes back to the original
relation and the pure membership sentence.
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
open Cuts

namespace Setup
variable {A : Mixed M} {d : M.Domain} {c : A.N.Domain} (t : A.Setup d c)

def Avoids (a b : M.Domain) (X : A.N.Domain) :=
  ∀ i j, A.N.mem (A.e i) X → A.N.mem (A.e j) X → i ≠ j →
    ∀ l, M.mem l d → ∀ q, t.G q → Palette.Cell_d (S := M) t.table.A.val i j l q →
      l = a ∨ l = b

def Wins :=
  ∃ a b, M.mem a d ∧ M.mem b d ∧ ∃ X, A.N.MemberSubset X (A.e A.length) ∧
    A.N.Equinumerous (pairing A.map.zfc) (A.e A.P.X) X ∧ t.Avoids a b X

theorem thin (s : t.Wins) :
    Thin_d (pairing A.map.zfc) (A.e d) (A.e A.P.X) (A.e A.length) c := by
  obtain ⟨a,b,h,k,X,l,r,w⟩ := s
  have em {a b} : A.N.mem (A.e a) (A.e b) ↔ M.mem a b :=
    image_member_l A.e A.map.inj A.map.full
  refine ⟨X,l,r,A.e a,em.mpr h,A.e b,em.mpr k,?_⟩
  intro x u y v ne
  obtain ⟨i,p,rfl⟩ := (A.map.full _ _).mp (l _ u)
  obtain ⟨j,o,rfl⟩ := (A.map.full _ _).mp (l _ v)
  obtain ⟨z,m,g⟩ := (t.paint _ (l _ u) _ (l _ v)).1
  obtain ⟨n,h',rfl⟩ := (A.map.full _ _).mp m
  obtain ⟨q,y,t'⟩ := (t.recovers i j n p o h').mp g
  rcases w _ _ u v (fun e => ne (congrArg A.e e)) _ h' q y t' with rfl|rfl
  · exact .inl g
  exact .inr g

theorem enumeration {a b} (i : M.mem a d) (j : M.mem b d)
    {f} (h : A.N.IsSetInjectionFromTo (pairing A.map.zfc) f (A.e A.P.X) (A.e A.length))
    (u : ∀ x y p q, Entry_d A.N x (A.e p) f → Entry_d A.N y (A.e q) f → x ≠ y →
      ∀ l, M.mem l d → ∀ r, t.G r → Palette.Cell_d (S := M) t.table.A.val p q l r →
        l = a ∨ l = b) : t.Wins := by
  obtain ⟨X,g⟩ := ZF.exists_range_of_setFunction (ZFC.models_zf_l A.map.zfc) (pairing A.map.zfc)
    h.1.1 h.1.2.1
  refine ⟨a,b,i,j,X,fun y m => h.1.output_mem_of_pairMember ((g y).mp m).choose_spec,
    ⟨f,⟨⟨h.1.1,h.1.2.1,?_⟩,h.2⟩,?_⟩,?_⟩
  · intro x k
    obtain ⟨y,_,e⟩ := h.1.2.2 _ k
    exact ⟨y,(g y).mpr ⟨x,e⟩,e⟩
  · intro y k
    obtain ⟨x,e⟩ := (g y).mp k
    exact ⟨x,h.1.input_mem_of_pairMember e,e⟩
  intro p q k l ne
  obtain ⟨x,e⟩ := (g _).mp k
  obtain ⟨y,v⟩ := (g _).mp l
  exact u x y p q e v (fun eq => ne (A.map.inj (h.1.1.2 _ _ _ e (eq.symm ▸ v))))

end Setup

theorem colors_of_selection
    (u : ∀ {d c} (t : A.Setup d c), t.Wins) : A.Colors := by
  intro d k a c p
  obtain ⟨e,rfl,⟨t⟩⟩ := A.setup k a p
  exact t.thin (u t)

end Mixed

def Selection := ∀ {M : Structure.{1}} {A : Mixed M} {d c} (t : A.Setup d c), t.Wins

theorem derive_of_selection (u : Selection) :
    Derives preparedTheory (forceable noGoal) :=
  derive_of_colors (fun A => A.colors_of_selection (fun t => u t))

theorem via_selection (u : Selection) (h : Consistent strongTheory) : Separation :=
  via_prepared (derive_of_selection u) h

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
