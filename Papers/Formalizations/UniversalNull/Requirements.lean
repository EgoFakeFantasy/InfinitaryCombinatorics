import Formalizations.UniversalNull.CheckedState

/-! Families of requirements activated by conditions. The two families
need not generate a generic filter on a product. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
variable {A B R S D V z b F G T x y a d t : M.Domain}

section
variable (M : Structure.{u})
set_predicate Rules_d / rules_m (A R z D V b F) in M :=
  ⟪(∀ x p, entry_sat_l(x,p,F) → x ∈ A ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(x,z) ∧ p ∈ D) ∧
    (∃ x, entry_sat_l(x,b,F)) ∧
    ∀ x p y q, entry_sat_l(x,p,F) → entry_sat_l(y,q,F) →
      ∀ r ∈ D, entry_sat_l(r,p,V) → entry_sat_l(r,q,V) →
      ∃ w s, entry_sat_l(w,s,F) ∧ entry_sat_l(r,s,V) ∧ entry_sat_l(w,x,R) ∧ entry_sat_l(w,y,R)⟫

set_predicate RuleName_d / ruleName_m (b A D F t) in M :=
  ⟪∀ s p, entry_sat_l(s,p,t) ↔ p ∈ D ∧
    ∃ x ∈ A, check_sat_l(b,x,s) ∧ entry_sat_l(x,p,F)⟫
end

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Cross_d / cross_m (A R z D V F G) in M using I :=
  ⟪∀ x p y q, entry_sat_l(x,p,F) → entry_sat_l(y,q,G) →
    ∀ r ∈ D, entry_sat_l(r,p,V) → entry_sat_l(r,q,V) →
    ∀ d, BooleanZF.meet_sat_d(A,R,x,y,d) → ¬ Formula.satisfies_extensionalEq_iff_eq(d,z)⟫

include Z in
theoremₛ name_rules (hb : M.mem b D) (A F : M.Domain) :
    ∃ t, Name_d M D t ∧ RuleName_d M b A D F t := by
  obtain_dep ⟨C,checks,_⟩ := check_image_l zf hb A
  obtainₛ P,prod := ⟪C × D⟫ using pairs
  obtainₛ t,read := ⟪u ∈ P | ∃ s p, kpair_sat_l(u,s,p) ∧
    ∃ x ∈ A, check_sat_l(b,x,s) ∧ entry_sat_l(x,p,F)⟫
  refine ⟨t,Submatrix.simple_name Z (N := A) hb ?_,?_⟩
  · intro u hu
    obtain_dep ⟨hp,s,p,key,x,hx,c,_⟩ := (read u).mp hu
    obtain_dep ⟨i,_,j,hj,k⟩ := (prod u).mp hp
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M k key
    exact ⟨i,j,hj,key,x,hx,c⟩
  intro s p
  constructor
  · rintro ⟨u,key,hu⟩
    obtain_dep ⟨hp,i,j,k,rest⟩ := (read u).mp hu
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key k
    obtain_dep ⟨a,_,d,hd,m⟩ := (prod u).mp hp
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key m
    exact ⟨hd,rest⟩
  rintro ⟨hp,x,hx,c,xp⟩
  obtain_dep ⟨u,key⟩ := (pairs).total s p
  exact ⟨u,key,(read u).mpr ⟨(prod u).mpr ⟨s,(checks s).mpr ⟨x,hx,c⟩,p,hp,key⟩,s,p,key,x,hx,c,xp⟩⟩

variable {Ω : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D Ω
variable (O : Cond_order_d M D V D) (gen : Generic_d M D V D Ω) (gb : Ω b)
    (j : M.Domain → (later).Domain)
    (chk : ∀ x s, Check_d M b x s → Qval_d M D V D Ω s (j x))
    (full : ∀ x y, (later).mem y (j x) ↔ ∃ w, M.mem w x ∧ j w = y)
    (inj : Function.Injective j)

def Active (M N : Structure.{u}) (j : M.Domain → N.Domain) (Ω : M.Domain → Prop)
    (F : M.Domain) (X : N.Domain) : Prop :=
  ∀ y, N.mem y X ↔ ∃ x p, Entry_d M x p F ∧ Ω p ∧ j x = y

/-- Activation also applies when the bottom is a condition in the carrier. -/
theoremₛ active_at (order : Cond_order_d M D V z) (g : Generic_d M D V z Ω) (h : Ω b)
    (e : M.Domain → (extension_l M zf D V z Ω).Domain)
    (checks : ∀ x s, Check_d M b x s → Qval_d M D V z Ω s (e x))
    (dom : ∀ x p, ent x p F → M.mem x A) (name : RuleName_d M b A D F t)
    {X : (extension_l M zf D V z Ω).Domain} (val : Qval_d M D V z Ω t X) :
    Active M (extension_l M zf D V z Ω) e Ω F X := by
  intro y
  constructor
  · intro hy
    obtain_dep ⟨s,p,sp,gp,sy⟩ := (qval_mem_l order zf g val).mp hy
    obtain_dep ⟨_,x,_,c,xp⟩ := (name s p).mp sp
    exact ⟨x,p,xp,gp,qval_unique_l (checks x s c) sy⟩
  rintro ⟨x,p,xp,gp,rfl⟩
  obtain_dep ⟨s,c,_⟩ := zf_check_l M zf (g.proper b h).1 x
  exact (qval_mem_l order zf g val).mpr
    ⟨s,p,(name s p).mpr ⟨(g.proper p gp).1,x,dom x p xp,c,xp⟩,gp,checks x s c⟩

include O gen chk gb in
theoremₛ active_of_domain (dom : ∀ x p, ent x p F → M.mem x A) (name : RuleName_d M b A D F t)
    {X : (later).Domain} (val : Qval_d M D V D Ω t X) : Active M (later) j Ω F X :=
  active_at Z O gen gb j chk dom name val

include O gen chk gb in
theoremₛ active_name (rules : Rules_d M A R z D V b F) (name : RuleName_d M b A D F t)
    {X : (later).Domain} (val : Qval_d M D V D Ω t X) : Active M (later) j Ω F X :=
  active_of_domain Z O gen gb j chk (fun x p xp => (rules.1 x p xp).1) name val

include O gen gb full inj in
theoremₛ active_base (rules : Rules_d M A R z D V b F)
    {X : (later).Domain} (act : Active M (later) j Ω F X) :
    Base_d (later) (j A) (j R) (j z) X := by
  obtain_dep ⟨i,ib⟩ := rules.2.1
  have edge := image_entry_iff_l j inj full (KP.exists_pair (ZF.modelsKP zf)) (preserves_zfc_l O Z gen).1
  refine ⟨?_,?_,⟨j i,(act _).mpr ⟨i,b,ib,gb,rfl⟩⟩,?_⟩
  · intro y hy
    obtain_dep ⟨x,p,xp,_,eq⟩ := (act y).mp hy
    exact (full A y).mpr ⟨x,(rules.1 x p xp).1,eq⟩
  · intro h
    obtain_dep ⟨x,p,xp,_,eq⟩ := (act _).mp h
    exact (rules.1 x p xp).2.1 (inj eq)
  intro v hv w hw
  obtain_dep ⟨x,p,xp,gp,rfl⟩ := (act v).mp hv
  obtain_dep ⟨y,q,yq,gq,rfl⟩ := (act w).mp hw
  obtain_dep ⟨r,gr,rp,rq⟩ := gen.directed p q gp gq
  obtain_dep ⟨a,s,as',rs,ax,ay⟩ := rules.2.2 x p y q xp yq r (gen.proper r gr).1 rp rq
  have gs := gen.upward r s gr (rules.1 a s as').2.2 rs
  exact ⟨j a,(act _).mpr ⟨a,s,as',gs,rfl⟩,(edge a x R).mp ax,(edge a y R).mp ay⟩

local_alias "J" => kpair_interpretation_l (later) (And.left (preserves_zfc_l O Z gen))
  (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l (preserves_zfc_l O Z gen))))

include gb full inj in
theoremₛ active_compatible (alg : BooleanZF.Cba_d pairs A R z)
    (f : Rules_d M A R z D V b F) (g : Rules_d M A R z D V b G)
    (cross : Cross_d pairs A R z D V F G)
    {X Y : (later).Domain} (xf : Active M (later) j Ω F X) (yg : Active M (later) j Ω G Y) :
    Compatible_d J (j A) (j R) (j z) X Y := by
  have L := preserves_zfc_l O Z gen
  have small := checked_algebra Z L j inj full alg
  refine ⟨small,active_base Z O gen gb j full inj f xf,
    active_base Z O gen gb j full inj g yg,?_⟩
  intro v hv w hw d m eq
  obtain_dep ⟨x,p,xp,gp,rfl⟩ := (xf v).mp hv
  obtain_dep ⟨y,q,yq,gq,rfl⟩ := (yg w).mp hw
  obtain_dep ⟨r,gr,rp,rq⟩ := gen.directed p q gp gq
  obtain_dep ⟨t,h⟩ := alg.meet x y (f.1 x p xp).1 (g.1 y q yq).1
  have same := (checked_meet Z L j inj full h).unique_l J (order L small) m
  exact cross x p y q xp yq r (gen.proper r gr).1 rp rq t h (inj (same.trans eq))

include O in
/-- A single ground-model truth graph works throughout the cone. A
generic meeting a trigger forces the associated element into the state. -/
theoremₛ activated_graph (hb : M.mem b D) (alg : BooleanZF.Cba_d pairs A R z)
    (f : Rules_d M A R z D V b F) (g : Rules_d M A R z D V b G)
    (cross : Cross_d pairs A R z D V F G) :
    ∃ t T, Name_d M D t ∧ Graph_d zf D V b t A T ∧
      ∀ Ω : M.Domain → Prop, Generic_d M D V D Ω → Ω b →
      let H := fun x => ∃ W, ent x W T ∧ ∃ p, Ω p ∧ M.mem p W
      ¬ H z ∧
      (∀ x y m, M.mem x A → M.mem y A → BooleanZF.Meet_d pairs A R x y m →
        (H m ↔ H x ∧ H y)) ∧
      (∀ x n, M.mem x A → BooleanZF.Imp_d pairs A R x z n → (H n ↔ ¬ H x)) ∧
      ∀ x p, (ent x p F ∨ ent x p G) → Ω p → H x := by
  obtain_dep ⟨a,ca,na,_⟩ := zf_check_l M zf hb A
  obtain_dep ⟨s,cs,ns,_⟩ := zf_check_l M zf hb R
  obtain_dep ⟨o,co,no,_⟩ := zf_check_l M zf hb z
  obtain_dep ⟨u,nu,ru⟩ := name_rules Z hb A F
  obtain_dep ⟨v,nv,rv⟩ := name_rules Z hb A G
  obtain_dep ⟨t,T,nt,graph,solve⟩ := choose_and_read Z O hb A a s o u v na ns no nu nv
  refine ⟨t,T,nt,graph,?_⟩
  intro Ω gen gb H
  have L := preserves_zfc_l O Z gen
  obtain_dep ⟨i,ci,all,mono⟩ := check_map_l O zf gen gb
  obtain_dep ⟨X,vx⟩ := name_value_l (R := V) (z := D) (U := Ω) nu
  obtain_dep ⟨Y,vy⟩ := name_value_l (R := V) (z := D) (U := Ω) nv
  have xf := active_name Z O gen gb i ci f ru vx
  have yg := active_name Z O gen gb i ci g rv vy
  have compatible := active_compatible Z O gen gb i all mono alg f g cross xf yg
  obtain_dep ⟨U,_,state,xu,yu,k,_,ck,read⟩ := solve Ω gen gb (i A) (i R) (i z) X Y
    (ci A a ca) (ci R s cs) (ci z o co) vx vy compatible
  obtain_dep ⟨_,_,fn,_⟩ := graph
  have hit x (hx : M.mem x A) : H x ↔ (later).mem (i x) U := by
    obtain_dep ⟨l,c,_⟩ := zf_check_l M zf hb x
    have eq := qval_unique_l (ci x l c) (ck x l c)
    rw [eq]
    refine ⟨fun ⟨W,xw,h⟩ => (read x W xw).mp h,?_⟩
    intro h
    obtain_dep ⟨W,_,xw⟩ := fn.2.2 x hx
    exact ⟨W,xw,(read x W xw).mpr h⟩
  refine ⟨fun hz => state.1.2.1 ((hit z alg.bot_mem).mp hz),?_,?_,?_⟩
  · intro x y m hx hy meet
    exact (hit m meet.1).trans ((state.2.2.1 _ ((image_member_l i mono all).mpr hx) _ ((image_member_l i mono all).mpr hy) _
      (checked_meet Z L i mono all meet)).trans (and_congr (hit x hx).symm (hit y hy).symm))
  · intro x n hx neg
    exact (hit n neg.1).trans ((state.2.2.2 _ ((image_member_l i mono all).mpr hx) _
      (checked_imp Z L i mono all alg hx neg)).trans (not_congr (hit x hx).symm))
  intro x p h gp
  rcases h with xp | xp
  · exact (hit x (f.1 x p xp).1).mpr (xu _ ((xf _).mpr ⟨x,p,xp,gp,rfl⟩))
  exact (hit x (g.1 x p xp).1).mpr (yu _ ((yg _).mpr ⟨x,p,xp,gp,rfl⟩))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
