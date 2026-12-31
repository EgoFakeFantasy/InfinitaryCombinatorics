import Formalizations.CHBracket.PoolPath
import Formalizations.CHBracket.TailSchedule

/-!
# A set of representatives with their protection schedules

The underlying condition lies below the fixed anchor modulo the root
filter. Only an internally finite row has to be protected for an extension.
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
variable {J i j p q a b c x y : S.Domain}
open Blend
variable {k B R L F D V X Y r s t u v z a' b' p' q' u' x' y' : S.Domain}
variable {M N O E H G A T W U Z₀ m n e f g h₀ l i' j' m' n' s' t' r' v' z' : S.Domain}
open Palette
open Grading
variable {π : Filtration S} {P : Run S π.k} {Δ : Grading π P F E M N}
variable {α β γ δ θ η Y₀ X₀ K H₀ Q₀ D₀ V₀ L₀ U₀ G₀ J₀ n₀ p₀ q₀ r₀ i₀ j₀ : S.Domain}
open ReadingRows
variable {C P₀ P₁ D₁ T₁ H₁ L₁ H₂ V₁ Y₁ F₁ Z₁ c₀ d₀ a₀ b₀ x₀ y₀ t₀ u₀ l₀ : S.Domain}
variable {g₀ : Grades π w}

namespace TailSystem
variable (τ : TailSystem π)
variable {A₀ B₀ C₀ T₀ E₀ R₀ O₀ Y₂ H₃ m₀ k₀ x₁ y₁ : S.Domain}

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Position_d / tailPosition_m (k w B R L E α G Q b p A) in S using I :=
  ⟪p ∈ Q ∧ tailLe_sat_l(k,B,R,L,α,G,b,p) ∧ tailSchedule_sat_l(w,E,α,A) ∧
    tailTracks_sat_l(k,w,B,R,L,E,α,p,A)⟫

set_predicate Link_d / tailLink_m (k w B R L E N α G n y x) in S :=
  ⟪∀ p A q C, kpair0_sat_l(x,p,A) → kpair0_sat_l(y,q,C) →
    tailRefines_sat_l(k,w,B,R,L,E,N,α,G,n,p,A,q,C)⟫

abbrev Position (g₀ : Grades π w) (b p A) :=
  Position_d (pairing π.z) π.k w π.B π.R π.L g₀.E τ.α τ.G τ.Q b p A
abbrev Link (g₀ : Grades π w) (n y x) :=
  Link_d (S := S) π.k w π.B π.R π.L g₀.E g₀.N τ.α τ.G n y x

structure Board (g₀ : Grades π w) (b Q R h : S.Domain) : Prop where
  hw : S.IsOmega w
  base : S.mem b τ.Q
  counted : π.Counted w
  iv : g₀.Intervals
  states : ∀ x, S.mem x Q ↔ ∃ p A, KPair_d S x p A ∧ τ.Position g₀ b p A
  order : ∀ n y x, Pool.Triple_d (S := S) R n y x ↔
    S.mem n w ∧ S.mem y Q ∧ S.mem x Q ∧ τ.Link g₀ n y x
  map : S.IsSetFunctionFromTo (pairing π.z) h Q τ.Q
  read : ∀ x p, Rd_entry_d x p h ↔ S.mem x Q ∧ ∃ A, KPair_d S x p A

theorem positions (g₀ : Grades π w) (b : S.Domain) :
    ∃ Q, ∀ x, S.mem x Q ↔ ∃ p A, KPair_d S x p A ∧ τ.Position g₀ b p A := by
  have zf' := ZFC.models_zf_l π.z
  have kp' := ZF.modelsKP zf'
  let E := g₀.E
  let k := π.k
  let B := π.B
  let R := π.R
  let L := π.L
  let α := τ.α
  let G := τ.G
  let H := τ.Q
  obtain ⟨Y,t⟩ := KP.kprod_exists_l kp' w E
  obtainₛ W,v := ⟪𝒫(Y)⟫
  obtain ⟨X,l⟩ := KP.kprod_exists_l kp' H W
  obtainₛ Q,d := ⟪x ∈ X | ∃ p A, kpair0_sat_l(x,p,A) ∧
    tailPosition_sat_l(k,w,B,R,L,E,α,G,H,b,p,A)⟫ using (pairing π.z)
  refine ⟨Q,fun _ => (d _).trans ⟨And.right,fun a => ⟨?_,a⟩⟩⟩
  obtain ⟨p,A,j,hp,_,s,_⟩ := a
  refine (l _).mpr ⟨p,hp,A,(v _).mpr ?_,j⟩
  intro z m
  obtain ⟨n,u,i,f,k₀,_⟩ := s.1 _ m
  exact (t _).mpr ⟨n,u,i,f,k₀⟩

theorem links (g₀ : Grades π w) (Q : S.Domain) :
    ∃ R, ∀ n y x, Pool.Triple_d (S := S) R n y x ↔
      S.mem n w ∧ S.mem y Q ∧ S.mem x Q ∧ τ.Link g₀ n y x := by
  have zf' := ZFC.models_zf_l π.z
  have kp' := ZF.modelsKP zf'
  let E := g₀.E
  let N := g₀.N
  let k := π.k
  let B := π.B
  let V := π.R
  let L := π.L
  let α := τ.α
  let G := τ.G
  obtain ⟨D,t⟩ := KP.kprod_exists_l kp' w Q
  obtain ⟨X,l⟩ := KP.kprod_exists_l kp' D Q
  obtainₛ R,u := ⟪z ∈ X | ∃ a x, kpair0_sat_l(z,a,x) ∧ ∃ n y, kpair0_sat_l(a,n,y) ∧
    tailLink_sat_l(k,w,B,V,L,E,N,α,G,n,y,x)⟫
  have r := cut_table kp' (R := fun a x => ∃ n y, KPair_d S a n y ∧ τ.Link g₀ n y x) l u
  refine ⟨R,fun n y x => ⟨?_,?_⟩⟩
  · rintro ⟨a,c,h⟩
    obtain ⟨m,x',n',y',f,v⟩ := (r.2 _ _).mp h
    obtain ⟨i,j,p,q,o⟩ := (t _).mp m
    obtain ⟨rfl,rfl⟩ := kpair_injective_l _ c f
    obtain ⟨rfl,rfl⟩ := kpair_injective_l _ c o
    exact ⟨j,q,x',v⟩
  rintro ⟨m,i,j,v⟩
  obtain ⟨a,c⟩ := (kp_pair_l kp').total n y
  exact ⟨a,c,(r.2 _ _).mpr ⟨(t _).mpr ⟨n,m,y,i,c⟩,j,n,y,c,v⟩⟩

theorem board (hw : S.IsOmega w) (hb : S.mem b τ.Q) (counted : π.Counted w)
    (iv : g₀.Intervals) : ∃ Q R h, τ.Board g₀ b Q R h := by
  have zf' := ZFC.models_zf_l π.z
  let D := τ.Q
  obtain ⟨Q,q⟩ := τ.positions g₀ b
  obtain ⟨R,r⟩ := τ.links g₀ Q
  obtainₛ H,f,v := ⟪x ∈ Q ↦ p ∈ D | ∃ A, kpair0_sat_l(x,p,A)⟫ using (pairing π.z)
  case total =>
    intro x m
    obtain ⟨p,A,k,_⟩ := (q _).mp m
    exact ⟨p,A,k⟩
  case unique =>
    rintro x _ p u ⟨_,d⟩ ⟨_,e⟩
    exact (kpair_injective_l _ d e).1
  case bound =>
    rintro x p m ⟨_,e⟩
    obtain ⟨u,_,l,j⟩ := (q _).mp m
    exact (kpair_injective_l _ l e).1 ▸ j.1
  exact ⟨Q,R,H,hw,hb,counted,iv,q,r,f,v⟩

end TailSystem
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
