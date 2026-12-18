import TowerCodes

/-! Projecting a pseudointersection through finite fibres. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Characteristics.Towers
open YesMetaZFC.SetTheory.Combinatorics YesMetaZFC.SetTheory.FilterZF
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N μ θ κ o η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "inf" => Sp_inf_d pairs w
local_alias "fe" => Fe_subset_d pairs w
local_alias "seq" => fun F i => M.IsSetFunction pairs F ∧ M.IsDomainOf pairs i F
local_alias "along" => Along pairs w

variable {Q' R' : M.Domain → M.Domain → Prop}

def Flat (M : Structure.{u}) (w s D E A : M.Domain) (Q : M.Domain → M.Domain → Prop) : Prop :=
  ∀ k, M.mem k A ↔ M.mem k w ∧ ∃ n, M.mem n s ∧ ∃ x, Tag_d M D E k n x ∧ Q n x

theoremₛ many (hw : M.IsOmega w) (book : Coding pairs w D E) (hs : inf s)
    (ok : along s (fun n => ∃ x, Cell_d M D n x ∧
      ∀ k, M.mem k w → Tag_d M D E k n x → M.mem k A)) : ¬ fin A := by
  intro fa
  obtain_dep ⟨B,fb,all⟩ := book.proj A fa
  have avoid : along s (fun n => ¬ M.mem n B) := ⟨B,fb,fun _ _ => id⟩
  obtain_dep ⟨n,_,⟨x,cell,stay⟩,no⟩ := Along.live Z hs (Along.both Z hw ok avoid)
  obtain_dep ⟨k,hk,t⟩ := book.total n x cell
  exact no (all k n x (stay k hk t) t)

theoremₛ flat_inf (hw : M.IsOmega w) (book : Coding pairs w D E) (hs : inf s)
    (read : Flat M w s D E A Q') (ok : along s (fun n => ∃ x, Cell_d M D n x ∧ Q' n x)) :
    inf A := by
  refine ⟨fun k hk => ((read k).mp hk).1,many Z hw book hs ?_⟩
  apply Along.mono Z (Along.both Z hw (on_set Z hw s) ok)
  rintro n ⟨ns,x,cell,q⟩
  exact ⟨x,cell,fun k hk tag => (read k).mpr ⟨hk,n,ns,x,tag,q⟩⟩

theoremₛ flat_down (book : Coding pairs w D E)
    (left : Flat M w s D E A Q') (right : Flat M w s D E B R')
    (down : along s (fun n => ∀ x, Cell_d M D n x → R' n x → Q' n x)) : fe B A := by
  obtain_dep ⟨Y,fy,h⟩ := down
  obtain_dep ⟨X,fx,small⟩ := book.thin Y fy
  refine ⟨X,fx,?_⟩
  intro k hk
  obtain_dep ⟨kw,n,hn,x,t,r⟩ := (right k).mp hk
  by_cases ny : M.mem n Y
  · exact .inr (small k n x ny t)
  exact .inl ((left k).mpr ⟨kw,n,hn,x,t,h n hn ny x t.1 r⟩)

variable (M : Structure.{u}) in
private set_predicate Pick_d / pick_m (D E B n x) in M :=
  ⟪∃ k ∈ B, tag_sat_l(D,E,k,n,x)⟫

/-- Only one row is needed to discard all spurious codes. The choice on
the resulting support works simultaneously for every row above B. -/
theoremₛ project (hw : M.IsOmega w) (book : Coding pairs w D E) (hs : inf s)
    (hb : inf B) (read : Flat M w s D E A Q') (sub : fe B A) :
    ∃ t v, inf t ∧ M.MemberSubset t s ∧ seq v t ∧ (∀ n x, ent n x v → Cell_d M D n x) ∧
      ∀ C, fe B C → along t (fun n => ∃ x, ent n x v ∧ ∃ k, M.mem k C ∧ Tag_d M D E k n x) := by
  obtainₛ t,r := ⟪n ∈ s | ∃ x, pick_sat_l(D,E,B,n,x)⟫
  have ts : M.MemberSubset t s := fun n hn => ((r n).mp hn).1
  have ht : inf t := by
    refine ⟨fun n hn => hs.1 n (ts n hn),?_⟩
    intro ft
    obtain_dep ⟨Y,fy,low⟩ := book.thin t ft
    have avoid : along B (fun k => ¬ M.mem k Y) := ⟨Y,fy,fun _ _ => id⟩
    obtain_dep ⟨k,kb,ka,no⟩ := Along.live Z hb (Along.both Z hw ((subset_iff Z).mp sub) avoid)
    obtain_dep ⟨_,n,ns,x,tag,_⟩ := (read k).mp ka
    exact no (low k n x ((r n).mpr ⟨ns,x,k,kb,tag⟩) tag)
  let ρ := (((Definable.nilEnv w).push D).push E).push B
  let φ : BinarySchema 3 := {
    code := closedₛ pick_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel n x : φ.denote ρ n x ↔ Pick_d M D E B n x :=
    readₛ pick_sat_l M Z.1 ((ρ.push n).push x)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨_,v,fv,all⟩ := ZFC.collect_choice_l pairs Z φ ρ t (fun n hn =>
    ((r n).mp hn).2.imp fun x ok => (rel n x).mpr ok)
  have pick n x (nx : ent n x v) := (rel n x).mp (all n x nx)
  refine ⟨t,v,ht,ts,⟨fv.1,fv.2.1⟩,?_,?_⟩
  · intro n x nx
    obtain_dep ⟨_,_,tag⟩ := pick n x nx
    exact tag.1
  rintro C ⟨X,fx,err⟩
  obtain_dep ⟨Y,fy,small⟩ := book.proj X fx
  refine ⟨Y,fy,?_⟩
  intro n hn ne
  obtain_dep ⟨x,_,nx⟩ := fv.2.2 n hn
  obtain_dep ⟨k,kb,tag⟩ := pick n x nx
  exact ⟨x,nx,k,(err k kb).resolve_right (fun h => ne (small k n x h tag)),tag⟩

theoremₛ project_row (book : Coding pairs w D E) (read : Flat M w s D E A Q')
    (ok : along t (fun n => ∃ x, ent n x v ∧ ∃ k, M.mem k A ∧ Tag_d M D E k n x)) :
    along t (fun n => ∃ x, ent n x v ∧ Q' n x) := by
  apply Along.mono Z ok
  rintro n ⟨x,nx,k,ka,tag⟩
  obtain_dep ⟨_,m,_,y,tag',q⟩ := (read k).mp ka
  obtain ⟨rfl,rfl⟩ := book.unique k n m x y tag tag'
  exact ⟨x,nx,q⟩

end Characteristics.Towers
end InfinitaryCombinatorics.CountableSupport
