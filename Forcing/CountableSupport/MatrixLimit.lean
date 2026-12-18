import MatrixRows

/-! The limit step in the Blass–Shelah complete-suborder induction for finite support rows. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}

variable (M : Structure.{u}) in
set_predicate Column_d / column_m (F G H K γ) in M :=
  ⟪∀ B R D V, entry_sat_l(γ,B,F) → entry_sat_l(γ,R,G) →
    entry_sat_l(γ,D,H) → entry_sat_l(γ,V,K) → Complete_d(B,R,D,V)⟫

/-- At every nonzero limit, finite support puts two old conditions
in one column. For reductions only the upper condition needs an
early column, since `square` handles every later strengthening. -/
theoremₛ limit (hw : M.IsOmega w)
    (low : Row_system_d pairs δ F G b) (high : Row_system_d pairs δ H K b)
    (fs : Row_system_supp_d pairs false w F) (gs : Row_system_supp_d pairs false w H)
    (lim : M.IsLimitOrdinal γ) (ih : ∀ i, M.mem i γ → Column_d M F G H K i) :
    Column_d M F G H K γ := by
  intro B R D V hb hr hd hv
  have incl i (hi : M.mem i γ) :=
    lim.1.transitive.memberSubset hi
  have sub : M.MemberSubset B D := by
    intro p hp
    obtain_dep ⟨i,A,T,hi,ha,ht,pa⟩ := earlier Z hw low fs lim hb hr hp
    obtain_dep ⟨C,S,hc,hs⟩ := prefix_rows Z high hd hi
    exact (high.links i γ C S D V hc hs hd hv (incl i hi)).mem p ((ih i hi A T C S ha ht hc hs).1 p pa)
  refine ⟨sub,?_,?_,?_⟩
  · intro p hp q hq
    obtain_dep ⟨i,A,T,hi,ha,ht,pa,qa⟩ := common Z hw low fs lim hb hr hp hq
    obtain_dep ⟨C,S,hc,hs⟩ := prefix_rows Z high hd hi
    have h := ih i hi A T C S ha ht hc hs
    have left := low.links i γ A T B R ha ht hb hr (incl i hi)
    have right := high.links i γ C S D V hc hs hd hv (incl i hi)
    exact (right.order p q (h.1 p pa) (h.1 q qa)).trans
      ((h.2.1 p pa q qa).trans (left.order p q pa qa).symm)
  · intro p hp q hq
    obtain_dep ⟨i,A,T,hi,ha,ht,pa,qa⟩ := common Z hw low fs lim hb hr hp hq
    obtain_dep ⟨C,S,hc,hs⟩ := prefix_rows Z high hd hi
    have h := ih i hi A T C S ha ht hc hs
    have left := of_link Z (low.links i γ A T B R ha ht hb hr (incl i hi))
    have right := of_link Z (high.links i γ C S D V hc hs hd hv (incl i hi))
    exact (right.2.2.1 p (h.1 p pa) q (h.1 q qa)).trans
      ((h.2.2.1 p pa q qa).trans (left.2.2.1 p pa q qa).symm)
  intro x hx
  obtain_dep ⟨i,C,S,hi,hc,hs,xc⟩ := earlier Z hw high gs lim hd hv hx
  obtain_dep ⟨A,T,ha,ht⟩ := prefix_rows Z low hb hi
  obtain_dep ⟨p,hp,red⟩ := (ih i hi A T C S ha ht hc hs).2.2.2 x xc
  have left := low.links i γ A T B R ha ht hb hr (incl i hi)
  have right := high.links i γ C S D V hc hs hd hv (incl i hi)
  exact ⟨p,left.mem p hp,fun q => square Z left right (high.stages γ D V hd hv).order sub hp xc red⟩

/-- Zero rows consist only of the shared empty condition. -/
theoremₛ zero (low : Row_system_d pairs δ F G b) (high : Row_system_d pairs δ H K b)
    (empty : ∀ x, ¬ M.mem x γ) : Column_d M F G H K γ := by
  intro B R D V hb hr hd hv
  have eq {P S p} (row : Row_stage_d M γ P S b) (hp : M.mem p P) : p = b := by
    apply Z.1.eq_of_same_members
    intro x
    refine iff_of_false ?_ (low.empty x)
    intro hx
    obtain_dep ⟨i,v,iv⟩ := (row.rows p hp).graph x hx
    exact empty i ((row.rows p hp).domain i v ⟨x,iv,hx⟩)
  have r := low.stages γ B R hb hr
  have s := high.stages γ D V hd hv
  have both {P S} (row : Row_stage_d M γ P S b) : cmp P S P b b :=
    ⟨b,below_refl_l row.order row.base (nz Z row.base),row.top b row.base⟩
  refine ⟨fun p hp => (eq r hp).symm ▸ s.base,?_,?_,?_⟩
  · intro p hp q hq
    rw [eq r hp,eq r hq]
    exact iff_of_true (s.top b s.base) (r.top b r.base)
  · intro p hp q hq
    rw [eq r hp,eq r hq]
    exact iff_of_true (both s) (both r)
  exact fun x hx => ⟨b,r.base,fun q hq _ => by rw [eq s hx,eq r hq]; exact both s⟩

theoremₛ induction (hw : M.IsOmega w)
    (low : Row_system_d pairs δ F G b) (high : Row_system_d pairs δ H K b)
    (fs : Row_system_supp_d pairs false w F) (gs : Row_system_supp_d pairs false w H)
    (step : ∀ i j, M.mem j δ → M.SuccessorOf j i →
      Column_d M F G H K i → Column_d M F G H K j)
    (hg : M.mem γ δ) : Column_d M F G H K γ := by
  let ρ := ((((Definable.nilEnv b).push F).push G).push H).push K
  let φ : UnarySchema 4 := {
    code := closedₛ column_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i : φ.denote ρ i ↔ Column_d M F G H K i :=
    readₛ column_sat_l M Z.1 (ρ.push i) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  have og := low.conditions.1.mem hg
  apply (rel γ).mp
  apply og.inductionWithin (φ.denote ρ)
  · obtain_dep ⟨C,sep⟩ := ZF.separation_exists_d zf φ.neg ρ γ
    exact ⟨C,fun i => by simpa only [schema_eval,UnarySchema.neg,Formula.satisfies_neg_iff] using sep i⟩
  intro i oi le ih
  have id' : M.mem i δ := le.elim (fun eq => eq.symm ▸ hg)
    (fun h => low.conditions.1.transitive γ hg i h)
  apply (rel i).mpr
  rcases oi.classify Z.1 with nil | ⟨j,_,succ⟩ | lim
  · exact zero Z low high nil
  · exact step j i id' succ ((rel j).mp (ih j succ.predecessor_mem))
  exact limit Z hw low high fs gs lim (fun j hj => (rel j).mp (ih j hj))

end Matrix
end InfinitaryCombinatorics.CountableSupport
