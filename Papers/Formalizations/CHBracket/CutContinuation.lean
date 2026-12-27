import Formalizations.CHBracket.CutSimultaneous

/-!
# Entering a projected value over the very same generic

The dense set asks for an actual extension of the marked condition.
It belongs to the transitive model as soon as the original level
table, cut, condition and open belong to it.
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

set_predicate Enter_d / enter_m (k B R L i U p a) in S :=
  ⟪∃ x ∈ U, rd_entry0_sat_l(x,p,R) ∧ Restrict_d(k,B,R,L,i,x,a)⟫

theorem enter_delta {n} (k B R L i U p a : Term n) : (enter_m k B R L i U p a).IsDelta0 :=
  .existsMem _ <| .conj (rd_entry0_delta_l ..) (restrict_delta ..)

namespace TransitiveModel
variable (M : TransitiveModel S)

theorem enter (k B R L i U p a : M.X.Domain) :
    Enter_d (S := M.X) k B R L i U p a ↔ Enter_d (S := S) k.val B.val R.val L.val i.val U.val p.val a.val := by
  let ρ : Env M.X 8 := ⟨![k,B,R,L,i,U,p,a],fun _ => k⟩
  exact (enter_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)).symm.trans
    ((M.delta (enter_delta ..) ρ).trans (enter_sat_l M.z.1 _ _ _ _ _ _ _ _ _))

theorem level (k B L i p : M.X.Domain) :
    Level_d (S := M.X) k B L i p ↔ Level_d (S := S) k.val B.val L.val i.val p.val := by
  let ρ : Env M.X 5 := ⟨![k,B,L,i,p],fun _ => k⟩
  exact (level_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
    ((M.delta (level_delta ..) ρ).trans (level_sat_l M.z.1 _ _ _ _ _ _))

theorem enter_in (k B R L i U p : M.X.Domain) : ∃ V, S.mem V M.U ∧
    ∀ a, S.mem a V ↔ S.mem a B.val ∧
      Enter_d (S := S) k.val B.val R.val L.val i.val U.val p.val a := by
  have sep : Sep_schema_d M.X := M.separation
  have ext := M.ext
  obtainₛ V, v := ⟪a ∈ B | enter_sat_l(k,B,R,L,i,U,p,a)⟫ via sep
  refine ⟨V.val,V.property,M.separated (B := B) (V := V)
    (f := fun a => Enter_d (S := S) k.val B.val R.val L.val i.val U.val p.val a) ?_⟩
  exact fun a => (v a).trans (and_congr_right (fun _ => M.enter k B R L i U p a))

theorem level_in (k B L i : M.X.Domain) : ∃ X, S.mem X M.U ∧
    ∀ p, S.mem p X ↔ Level_d (S := S) k.val B.val L.val i.val p := by
  have sep : Sep_schema_d M.X := M.separation
  have ext := M.ext
  obtainₛ X, x := ⟪p ∈ B | level_sat_l(k,B,L,i,p)⟫ via sep
  have t := M.separated (B := B) (V := X) (f := fun a => Level_d (S := S) k.val B.val L.val i.val a)
    (fun a => (x a).trans (and_congr_right (fun _ => M.level k B L i a)))
  exact ⟨_,X.property,fun p => (t p).trans ⟨And.right,fun v => ⟨v.1,v⟩⟩⟩

end TransitiveModel

namespace System
variable (P : System S J) {d U V W X Y K : S.Domain}

def MeetsAt (Y i : S.Domain) (G : S.Domain → Prop) :=
  ∀ a, G a → ∀ D, S.mem D Y → (∀ q, P.Level i q → P.Le q a →
    ∃ b, P.Level i b ∧ P.Le b q ∧ S.mem b D) → ∃ b, G b ∧ S.mem b D

theorem extend_value (u : P.Value p U) (t : S.mem x U) :
    ∃ y, P.Has y ∧ P.Le y x ∧ P.Le y p := by
  have Z := P.zf
  let B := P.B
  let R := P.R
  obtainₛ A, h := ⟪q ∈ B | rd_entry0_sat_l(q,p,R)⟫
  obtain ⟨V,g⟩ := P.hull A
  have sub : S.MemberSubset A P.B := fun _ m => ((h _).mp m).1
  have hp := u.1.1 _ u.2.1
  have v := u.2.2 _ (P.open_hull sub g) ((g p).mpr
    ⟨hp,fun q m e => ⟨q,(h _).mpr ⟨m,e⟩,P.refl m⟩⟩)
  have hx := u.1.1 _ t
  obtain ⟨y,k,l⟩ := ((g x).mp (v x t)).2 x hx (P.refl hx)
  exact ⟨y,sub _ k,l,((h _).mp k).2⟩

theorem enter_dense (k : S.mem i J) (o : P.Open U) (v : P.Value p V)
    (s : S.MemberSubset U V) (t : P.Pr i U W) (l : P.Level i q)
    (a' : S.mem a W) (e : P.Le q a) :
    ∃ b, P.Level i b ∧ P.Le b q ∧ ∃ x, S.mem x U ∧ P.Le x p ∧ P.Cut i x b := by
  obtain ⟨x,h,u⟩ := (t.2 _ (t.1 _ a')).mp a' q l.1 e q l.1 (P.self l)
  obtain ⟨y,m,r,g⟩ := P.extend_value v (s x h)
  obtain ⟨b,c⟩ := P.cut k m
  exact ⟨b,P.level c,P.least c l (P.trans m (o.1 _ h) l.1 r u),
    y,o.2.1 _ h _ m r,g,c⟩

theorem continue_at (k : S.mem i J) (o : P.Open U) (v : P.Value p V)
    (s : S.MemberSubset U V) (t : P.Pr i U W) (u : S.mem a W)
    {G} (g : P.MeetsAt Y i G) (h : G a)
    (pool : ∃ D, S.mem D Y ∧ ∀ q, S.mem q D ↔ P.Has q ∧
      ∃ x, S.mem x U ∧ P.Le x p ∧ P.Cut i x q) :
    ∃ b, G b ∧ ∃ x, S.mem x U ∧ P.Le x p ∧ P.Cut i x b := by
  obtain ⟨D,m,d⟩ := pool
  obtain ⟨b,l,r⟩ := g _ h _ m (by
    intro q n e
    obtain ⟨b,l,f,y⟩ := P.enter_dense k o v s t n u e
    exact ⟨b,l,f,(d _).mpr ⟨l.1,y⟩⟩)
  exact ⟨b,l,((d _).mp r).2⟩

end System
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
