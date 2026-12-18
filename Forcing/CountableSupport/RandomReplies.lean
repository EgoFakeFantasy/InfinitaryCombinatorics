import RandomBarrier

/-! Replies to a dense-set request and a finite batch of name tables. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomTree
open RandomCode CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal YesMetaZFC.SetTheory.Descriptive
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "aux" => Miller.Poset_d pairs w B R S
local_alias "order" => TreeFactor.TreeOrder_d (M := M) Laver.test w A T S

section
variable (I : kpair_convention_l.Interpretation M)

/-- The child inherits every old column. A requested test gets some
column, possibly depending on the child. -/
set_predicate Jump_d / jump_m (w S A B Y U z i y) in M using I :=
  ⟪∃ t p h s q g, tag_sat_l(z,t,p,h) ∧ tag_sat_l(y,s,q,g) ∧ h ⊆ g ∧
    (∀ H ∈ U, ∃ j ∈ w, entry_sat_l(j,H,g)) ∧
    Miller.narrow_sat_l(p,s,q) ∧ Laver.barrier_sat_l(S,A,Y,q) ∧
    ∃ u ∈ p, fseq_end_sat_l(w,u,t,i) ∧ u ⊆ s ∧
      (Formula.satisfies_extensionalEq_iff_eq(A,B) ∨ Formula.satisfies_extensionalEq_iff_eq(u,s))⟫

set_predicate Offers_d / offers_m (w S A B D Y U z C) in M using I :=
  ⟪∀ f, f ∈ C ↔ (∀ a ∈ f, ∃ i ∈ w, ∃ y ∈ D, kpair_sat_l(a,i,y)) ∧
    RandomGame.reply_sat_l(w,D,f) ∧
    ∀ i ∈ w, ∀ y, entry_sat_l(i,y,f) → Jump_d(w,S,A,B,Y,U,z,i,y)⟫
end

theoremₛ offers (w S A B D Y U z : M.Domain) :
    ∃ C, Offers_d pairs w S A B D Y U z C := by
  obtainₛ W,pr := ⟪w × D⟫ using pairs
  obtainₛ C,cut := ⟪f ∈ 𝒫(W) | RandomGame.reply_sat_l(w,D,f) ∧
    ∀ i ∈ w, ∀ y, entry_sat_l(i,y,f) → jump_sat_l(w,S,A,B,Y,U,z,i,y)⟫ using pairs
  exact ⟨C,fun f => (cut f).trans (and_congr
    ⟨fun sub a ha => (pr a).mp (sub a ha),fun all a ha => (pr a).mpr (all a ha)⟩ Iff.rfl)⟩

theoremₛ nonempty (hw : M.IsOmega w) (m : aux) (trees : Trees M w S A T B)
    (space : Arena_d pairs w A Q D) (hz : M.mem z D) (dense : Dense_set_d M A T A Y)
    (fu : fin U) (sub : M.MemberSubset U Q) (req : Offers_d pairs w S A B D Y U z C) :
    ∃ f, M.mem f C := by
  obtain_dep ⟨t,p,hp,h,zt,_,split,flags⟩ := (space z).mp hz
  obtain_dep ⟨g,fg,hg,all⟩ := extend Z hw flags fu sub
  obtainₛ F,cut := ⟪i ∈ w | ∃ u ∈ p, fseq_end_sat_l(w,u,t,i)⟫ using pairs
  let ρ := (((((((Definable.nilEnv w).push w).push S).push A).push B).push Y).push U).push z
  let φ : BinarySchema 7 := {
    code := closedₛ jump_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i y : φ.denote ρ i y ↔ Jump_d pairs w S A B Y U z i y :=
    readₛ jump_sat_l pairs Z.1 ((ρ.push i).push y)
      (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,fn,pick⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := F) (Y := D) (by
    intro i hi
    obtain_dep ⟨_,u,up,tu⟩ := (cut i).mp hi
    obtain_dep ⟨s,q,hq,sq,fork,narrow,us,kind,bar⟩ :=
      barrier Z hw m trees hp split up (Fseq_end_d.subset_l pairs tu) dense
    obtain_dep ⟨y,tag'⟩ := tag Z s q g
    exact ⟨y,(space y).mpr ⟨s,q,hq,g,tag',sq,fork,fg⟩,(rel i y).mpr
      ⟨t,p,h,s,q,g,zt,tag',hg,all,narrow,bar,u,up,tu,us,kind⟩⟩)
  refine ⟨f,(req f).mpr ⟨?_,⟨fun _ _ _ iy => fn.output_mem_of_pairMember iy,
    fun i _ y a iy ia => ?_,?_⟩,fun i _ y iy => (rel i y).mp (pick i y iy)⟩⟩
  · intro a ha
    obtain_dep ⟨i,y,k⟩ := fn.1.1 a ha
    have e : ent i y f := ⟨a,k,ha⟩
    exact ⟨i,((cut i).mp (fn.input_mem_of_pairMember e)).1,y,fn.output_mem_of_pairMember e,k⟩
  · rw [fn.1.2 i y a iy ia]
    exact fun _ => Iff.rfl
  intro n hn
  obtain_dep ⟨i,hi,ni,u,up,tu⟩ := split n hn
  obtain_dep ⟨y,_,iy⟩ := fn.2.2 i ((cut i).mpr ⟨hi,u,up,tu⟩)
  exact ⟨i,hi,ni,y,iy⟩

theoremₛ strengthen (a : Offers_d pairs w S A B D X U z C)
    (b : Offers_d pairs w S A B D Y V z F) (weak : M.MemberSubset U V)
    (refineY : ∀ q, M.mem q Y → ∃ d, M.mem d A ∧ M.mem d X ∧ M.MemberSubset q d) :
    M.MemberSubset F C := by
  intro f hf
  obtain ⟨pack,r,jump⟩ := (b f).mp hf
  refine (a f).mpr ⟨pack,r,?_⟩
  intro i hi y iy
  obtain_dep ⟨t,p,h,s,q,g,k,l,hg,all,nar,bar,end'⟩ := jump i hi y iy
  refine ⟨t,p,h,s,q,g,k,l,hg,fun H e => all H (weak H e),nar,?_,end'⟩
  intro r sub tall
  obtain_dep ⟨v,hv,d,_,dy,inc⟩ := bar r sub tall
  obtain_dep ⟨e,he,ex,de⟩ := refineY d dy
  exact ⟨v,hv,e,he,ex,fun x hx vx => de x (inc x hx vx)⟩

end RandomTree
end InfinitaryCombinatorics.CountableSupport
