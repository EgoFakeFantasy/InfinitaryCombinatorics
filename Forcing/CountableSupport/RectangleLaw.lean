import RectangleLimit

/-! Disjoint subplans have simultaneous reductions at every column. -/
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
variable (hw : M.IsOmega w) (tr : Fork pairs w b δ F G H K F' G')
include hw tr

omit hw in
theoremₛ hold (hb : ent i B F) (hr : ent i R G) (hc : ent i C H) (ht : ent i J K)
    (hd : ent i D F') (hv : ent i V G') (h : Rect_d M B R C J D V x p q) :
    Holds_d M F G H K F' G' x p q i := by
  intro B' R' C' J' D' V' a b c d e f
  rw [tr.left.conditions.2.1.2 _ _ _ a hb,tr.left.relations.2.1.2 _ _ _ b hr,
    tr.right.conditions.2.1.2 _ _ _ c hc,tr.right.relations.2.1.2 _ _ _ d ht,
    tr.upper.conditions.2.1.2 _ _ _ e hd,tr.upper.relations.2.1.2 _ _ _ f hv]
  exact h

theoremₛ apart_limit (hg : M.mem γ δ) (lim : M.IsLimitOrdinal γ)
    (ih : ∀ i, M.mem i γ → Joint_d M F G H K F' G' i) : Joint_d M F G H K F' G' γ := by
  intro B R C J D V hb hr hc ht hd hv x hx
  obtain_dep ⟨i,E,I,hi,he,hn,xe⟩ := earlier Z hw tr.upper tr.hs lim hd hv hx
  obtain_dep ⟨A,T,ha,hi'⟩ := prefix_rows Z tr.left hb hi
  obtain_dep ⟨P,Q,hp,hq⟩ := prefix_rows Z tr.right hc hi
  obtain_dep ⟨p,q,red⟩ := ih i hi A T P Q E I ha hi' hp hq he hn x xe
  exact ⟨p,q,persists Z hw tr hg i hi (hold Z tr ha hi' hp hq he hn red)
    B R C J D V hb hr hc ht hd hv⟩

/-- Every upper condition admits a reduction to a rectangle.
The upper history may contain steps on neither side. -/
theoremₛ apart (hg : M.mem γ δ) : Joint_d M F G H K F' G' γ := by
  let ρ := ((((((Definable.nilEnv b).push F).push G).push H).push K).push F').push G'
  let φ : UnarySchema 6 := {
    code := closedₛ joint_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i : φ.denote ρ i ↔ Joint_d M F G H K F' G' i :=
    readₛ joint_sat_l M Z.1 (ρ.push i) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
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
  · intro B R C J D V hb hr hc ht hd hv x hx
    have eq {P S p} (row : Row_stage_d M i P S b) (hp : M.mem p P) : p = b := by
      apply Z.1.eq_of_same_members
      intro y
      refine iff_of_false ?_ (tr.upper.empty y)
      intro hy
      obtain_dep ⟨a,v,av⟩ := (row.rows p hp).graph y hy
      exact nil a ((row.rows p hp).domain a v ⟨y,av,hy⟩)
    have left := tr.left.stages i B R hb hr
    have right := tr.right.stages i C J hc ht
    have top := tr.upper.stages i D V hd hv
    refine ⟨b,b,hx,left.base,right.base,?_⟩
    intro r hr _ s hs _
    rw [eq left hr,eq right hs]
    exact ⟨x,hx,top.order.refl _ hx,top.top _ hx,top.top _ hx⟩
  · exact apart_step Z tr id' succ ((rel j).mp (ih j succ.predecessor_mem))
  exact apart_limit Z hw tr id' lim (fun k hk => (rel k).mp (ih k hk))

variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate Rectangles_d / rectangles_m () in M using I, hE :=
  ⟪∀ w b δ X L S U W F G H K P Q, Formula.satisfies_isOmega_iff(w) → Grid_d(w,b,δ,X,L) →
    Cell_d(L,S,F,G) → Cell_d(L,U,H,K) → Cell_d(L,W,P,Q) → S ⊆ W → U ⊆ W → Split_d(S,U) →
    ∀ i ∈ δ, Joint_d(F,G,H,K,P,Q,i)⟫

noncomputable def rectangles : Sentence := ⟨rectangles_m,rectangles_m_freeClosed⟩

omit hw tr in
theoremₛ derives_rectangles : Derives ZFC rectangles := by
  apply Values.derive_on_countable_grounds
  intro N C _ _ η
  let I := kpair_interpretation_l N C.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C)))
  apply (rectangles_sat_l I C.1 η).mpr
  intro w b δ X L S U W F G H K P Q hw mat f g h sw uw dis i hi
  exact apart C hw (fork C hw mat f g h sw uw dis) hi

end Matrix
end InfinitaryCombinatorics.CountableSupport
