import RectangleAdvance

/-! Simultaneous persistence along the two lower histories, by internal induction. -/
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
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {B' R' C' J' D' V' E' I' F' G' H' K' S' U' X' Y' : M.Domain}
variable (M : Structure.{u}) in
set_predicate Persists_d / persists_m (F G H K P Q x p q j) in M :=
  ⟪∀ i ∈ j, Holds_d(F,G,H,K,P,Q,x,p,q,i) → Holds_d(F,G,H,K,P,Q,x,p,q,j)⟫

variable (hw : M.IsOmega w) (tr : Fork pairs w b δ F G H K F' G')
include hw tr

/-- The two lower refinements need not appear in the same
prefix initially. Choose a stage late enough for both, still
below the limit, and use the original rectangle at that stage. -/
theoremₛ keep_limit (lim : M.IsLimitOrdinal γ)
    (ih : ∀ j, M.mem j γ → Persists_d M F G H K F' G' x p q j) :
    Persists_d M F G H K F' G' x p q γ := by
  intro i hi rect B R C J D V hb hr hc ht hd hv
  obtain_dep ⟨B',R',hb',hr'⟩ := prefix_rows Z tr.left hb hi
  obtain_dep ⟨C',J',hc',ht'⟩ := prefix_rows Z tr.right hc hi
  obtain_dep ⟨D',V',hd',hv'⟩ := prefix_rows Z tr.upper hd hi
  have le := lim.1.transitive.memberSubset hi
  have h := rect B' R' C' J' D' V' hb' hr' hc' ht' hd' hv'
  refine ⟨(tr.upper.links i γ D' V' D V hd' hv' hd hv le).mem _ h.1,
    (tr.left.links i γ B' R' B R hb' hr' hb hr le).mem _ h.2.1,
    (tr.right.links i γ C' J' C J hc' ht' hc ht le).mem _ h.2.2.1,?_⟩
  intro r rB rp s sC sq
  obtain_dep ⟨j,A,T,hj,ij,ha,htj,ra⟩ := later Z hw tr.left tr.fs lim hi hb hr rB
  obtain_dep ⟨k,E,I,hk,jk,he,hi',se⟩ := later Z hw tr.right tr.gs lim hj hc ht sC
  obtain_dep ⟨P,Q,hp,hq⟩ := prefix_rows Z tr.left hb hk
  obtain_dep ⟨X,Y,hx,hy⟩ := prefix_rows Z tr.upper hd hk
  have ik := (lim.1.mem hk).transitive j jk i ij
  have rk := (tr.left.links j k A T P Q ha htj hp hq
    ((lim.1.mem hk).transitive.memberSubset jk)).mem r ra
  have kg := lim.1.transitive.memberSubset hk
  have h' := ih k hk i ik rect P Q E I X Y hp hq he hi' hx hy
  obtain_dep ⟨u,hu,ux,ur,us⟩ := h'.2.2.2 r rk
    (((tr.left.links k γ P Q B R hp hq hb hr kg).order _ _ rk h'.2.1).mp rp)
    s se (((tr.right.links k γ E I C J he hi' hc ht kg).order _ _ se h'.2.2.1).mp sq)
  have lift' := tr.upper.links k γ X Y D V hx hy hd hv kg
  have kd := (tr.upper.conditions.2.2 k).mpr ⟨X,hx⟩
  have rX := (tr.side k kd P Q X Y hp hq hx hy).1 r rk
  have sX := (tr.other k kd E I X Y he hi' hx hy).1 s se
  exact ⟨u,lift'.mem _ hu,(lift'.order _ _ hu h'.1).mpr ux,
    (lift'.order _ _ hu rX).mpr ur,(lift'.order _ _ hu sX).mpr us⟩

theoremₛ persists (hg : M.mem γ δ) : Persists_d M F G H K F' G' x p q γ := by
  let ρ := (((((((((Definable.nilEnv b).push F).push G).push H).push K).push F').push G').push x).push p).push q
  let φ : UnarySchema 9 := {
    code := closedₛ persists_m (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i : φ.denote ρ i ↔ Persists_d M F G H K F' G' x p q i :=
    readₛ persists_sat_l M Z.1 (ρ.push i) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  have og := tr.upper.conditions.1.mem hg
  apply (rel γ).mp
  apply og.inductionWithin (φ.denote ρ)
  · obtain_dep ⟨C,sep⟩ := ZF.separation_exists_d zf φ.neg ρ γ
    exact ⟨C,fun i => by simpa only [schema_eval,UnarySchema.neg,Formula.satisfies_neg_iff] using sep i⟩
  intro i oi le ih
  have id' : M.mem i δ := le.elim (fun eq => eq.symm ▸ hg)
    (fun h => tr.upper.conditions.1.transitive γ hg i h)
  apply (rel i).mpr
  rcases oi.classify Z.1 with nil | ⟨j,_,succ⟩ | lim
  · exact fun k hk => (nil k hk).elim
  · intro k hk rect
    apply keep_step Z tr id' succ
    rcases (succ k).mp hk with kj | eq
    · exact (rel j).mp (ih j succ.predecessor_mem) k kj rect
    exact (Z.1.eq_of_same_members k j eq) ▸ rect
  exact keep_limit Z hw tr lim (fun k hk => (rel k).mp (ih k hk))

end Matrix
end InfinitaryCombinatorics.CountableSupport
