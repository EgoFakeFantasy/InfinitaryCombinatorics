import CantorBook
import CantorIdeal

/-! Measurable sets of the internal Cantor space via clopen approximations. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace CantorMass
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

variable (M : Structure.{u}) in
set_predicate Outside_d / outside_m (U X Y) in M :=
  ⟪∀ x, x ∉ U → (x ∈ X ↔ x ∈ Y)⟫

section
variable (J : kpair_convention_l.Interpretation M)

/-- An open exceptional set of measure at most 2⁻ⁱ. -/
set_predicate Error_d / error_m (w P i U) in M using J :=
  ⟪open_sat_l(w,P,U) ∧ light_sat_l(w,P,i,U)⟫

/-- Inclusion in the completed fair-coin measure algebra. -/
set_predicate Almost_d / almost_m (w P X Y) in M using J :=
  ⟪∀ i ∈ w, ∃ U, Error_d(w,P,i,U) ∧ ∀ x ∈ X, x ∉ Y → x ∈ U⟫

/-- Clopen approximation in outer measure, including every subset
of a null set. Neither standard ω nor an external Borel code is used. -/
set_predicate Meas_d / meas_m (w P X) in M using J :=
  ⟪X ⊆ P ∧ ∀ i ∈ w, ∃ U C, Error_d(w,P,i,U) ∧ clopen_sat_l(w,P,C) ∧ outside_sat_l(U,X,C)⟫

/-- A bound that is stable under arbitrarily small errors. The two
exceptional sets have independent indices. -/
set_predicate Bound_d / bound_m (w P k X) in M using J :=
  ⟪∀ i ∈ w, ∃ U V, Error_d(w,P,i,U) ∧ Error_d(w,P,k,V) ∧
    ∀ x ∈ X, x ∉ U → x ∈ V⟫

end

theoremₛ empty_error (hw : M.IsOmega w) (P i : M.Domain) :
    ∃ U, Error_d pairs w P i U ∧ ∀ x, ¬ M.mem x U := by
  obtainₛ U,empty := ⟪∅[M]⟫
  have op : Open_d M w P U := ⟨fun x e => (empty x e).elim,fun x e => (empty x e).elim⟩
  exact ⟨U,⟨op,light Z P (tiny_empty Z hw i empty)⟩,empty⟩

theoremₛ error_add (hw : M.IsOmega w) (py : pow P w) (hj : M.mem j w) (ij : M.mem i j)
    (a : Error_d pairs w P j A) (b : Error_d pairs w P j B) :
    ∃ U, Error_d pairs w P i U ∧ ∀ x, M.mem x U ↔ M.mem x A ∨ M.mem x B := by
  obtainₛ U,un := ⟪A ∪ B⟫
  exact ⟨U,⟨open_union a.1 b.1 un,
    light_pair Z hw py hj ij a.1 b.1 a.2 b.2 (fun x => (un x).mp)⟩,un⟩

theoremₛ error_weaken (a : Error_d pairs w P j A) (ij : M.MemberSubset i j) :
    Error_d pairs w P i A :=
  ⟨a.1,fun X cl sub => soften Z (a.2 X cl sub) ij (fun _ h => h)⟩

theoremₛ almost_incl (hw : M.IsOmega w) (P : M.Domain) (sub : M.MemberSubset X Y) :
    Almost_d pairs w P X Y := by
  intro i _
  obtain_dep ⟨U,e,_⟩ := empty_error Z hw P i
  exact ⟨U,e,fun x hx no => (no (sub x hx)).elim⟩

theoremₛ almost_trans (hw : M.IsOmega w) (py : pow P w)
    (a : Almost_d pairs w P X Y) (b : Almost_d pairs w P Y A) : Almost_d pairs w P X A := by
  intro i hi
  obtain_dep ⟨j,s,hj⟩ := hw.1.2 _ hi
  obtain_dep ⟨U,u,f⟩ := a j hj
  obtain_dep ⟨V,v,g⟩ := b j hj
  obtain_dep ⟨W,e,un⟩ := error_add Z hw py hj s.predecessor_mem u v
  refine ⟨W,e,fun x hx no => (un x).mpr ?_⟩
  by_cases xy : M.mem x Y
  · exact .inr (g x xy no)
  exact .inl (f x hx xy)

theoremₛ almost_null (sub : M.MemberSubset X P)
    (diff : ∀ x, M.mem x A ↔ M.mem x X ∧ ¬ M.mem x Y) :
    Almost_d pairs w P X Y ↔ Null_d pairs w P A := by
  constructor
  · intro le
    refine ⟨fun x h => sub x ((diff x).mp h).1,?_⟩
    intro i hi
    obtain_dep ⟨U,e,f⟩ := le i hi
    exact ⟨U,e.1,e.2,fun x h => f x ((diff x).mp h).1 ((diff x).mp h).2⟩
  intro nul i hi
  obtain_dep ⟨U,op,lt,sub⟩ := nul.2 i hi
  exact ⟨U,⟨op,lt⟩,fun x h no => sub x ((diff x).mpr ⟨h,no⟩)⟩

theoremₛ bound_down (hw : M.IsOmega w) (py : pow P w)
    (le : Almost_d pairs w P X Y) (b : Bound_d pairs w P k Y) : Bound_d pairs w P k X := by
  intro i hi
  obtain_dep ⟨j,s,hj⟩ := hw.1.2 _ hi
  obtain_dep ⟨U,u,f⟩ := le j hj
  obtain_dep ⟨V,A,v,a,g⟩ := b j hj
  obtain_dep ⟨W,e,un⟩ := error_add Z hw py hj s.predecessor_mem u v
  refine ⟨W,A,e,a,fun x hx no => g x ?_ (fun h => no ((un x).mpr (.inr h)))⟩
  exact Classical.byContradiction (fun h => no ((un x).mpr (.inl (f x hx h))))

theoremₛ open_piece (hw : M.IsOmega w) (py : pow P w) (op : Open_d M w P X)
    (hi : M.mem i w) :
    ∃ C U, Clopen_d M w P C ∧ M.MemberSubset C X ∧ Error_d pairs w P i U ∧
      ∀ x, M.mem x U ↔ M.mem x X ∧ ¬ M.mem x C := by
  obtain_dep ⟨b,hb,_,small⟩ := approximate Z hw py hi hi X
  obtain_dep ⟨C,h⟩ := layer Z P X b
  have cl := clopen_layer hb h
  obtainₛ U,diff := ⟪x ∈ X | x ∉ C⟫
  refine ⟨C,U,cl,layer_sub h,⟨open_diff Z hw op cl diff,?_⟩,diff⟩
  intro A ca sub
  exact small C h A ca (fun x hx => ((diff x).mp (sub x hx)).1)
    (fun x hx => ((diff x).mp (sub x hx)).2)

theoremₛ meas_open (hw : M.IsOmega w) (py : pow P w) (a : Open_d M w P A) :
    Meas_d pairs w P A := by
  refine ⟨a.1,?_⟩
  intro i hi
  obtain_dep ⟨C,U,cl,sub,e,diff⟩ := open_piece Z hw py a hi
  exact ⟨U,C,e,cl,fun x no =>
    ⟨fun h => Classical.byContradiction (fun n => no ((diff x).mpr ⟨h,n⟩)),sub x⟩⟩

theoremₛ meas_null (hw : M.IsOmega w) (a : Null_d pairs w P A) : Meas_d pairs w P A := by
  refine ⟨a.1,?_⟩
  obtainₛ C,empty := ⟪∅[M]⟫
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  intro i hi
  obtain_dep ⟨U,op,lt,sub⟩ := a.2 i hi
  exact ⟨U,C,⟨op,lt⟩,⟨fun x e => (empty x e).elim,o,ho,fun x e => (empty x e).elim⟩,
    fun x no => iff_of_false (fun h => no (sub x h)) (empty x)⟩

end CantorMass
end InfinitaryCombinatorics.CountableSupport
