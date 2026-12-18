import LaverPaint
import LaverClub

/-! Pure solutions of the colour and ordinary dense-set tasks. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Laver
open YesMetaZFC.SetTheory.Descriptive Miller
variable {ω S A T B R p q r t s v u x D : M.Domain}
local_alias "order" => TreeFactor.TreeOrder_d (M := M) test ω A T S
local_alias "aux" => Miller.Poset_d pairs ω B R S
variable {X Y F J Q K L C W H E c a b i j k n l d f g h z y o P w : M.Domain}

variable {N U G : M.Domain}

/- We use the same test on X and its complement. The first case
records a genuine finite bound, so no positivity assumption on a
name is necessary. -/
variable (M : Structure.{u}) in
set_predicate Colour_d / colour_m (ω A H X i q) in M :=
  ⟪(∃ k ∈ ω, ends_sat_l(ω,A,H,k,q)) ∨
    ∃ n ∈ ω, i ∈ n ∧ n ∈ X ∧ assures_sat_l(A,H,n,q)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Stop_d / stop_m (ω A H p t k q) in M using I :=
  ⟪q ∈ A ∧ q ⊆ p ∧ trunk_sat_l(ω,q,t) ∧ ends_sat_l(ω,A,H,k,q)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Start_d / start_m (ω A H p t n q) in M using I :=
  ⟪q ∈ A ∧ q ⊆ p ∧ trunk_sat_l(ω,q,t) ∧ assures_sat_l(A,H,n,q)⟫

structure Reflects (I : kpair_convention_l.Interpretation M) (ω S A H N : M.Domain) : Prop where
  options : ∀ p, M.mem p A → M.mem p N → ∀ x, M.mem x S → ∀ i, M.mem i ω →
    ∃ Y, M.mem Y N ∧ Options_d I ω A H p x i Y
  start : ∀ p, M.mem p A → M.mem p N → ∀ x, M.mem x S → ∀ n, M.mem n ω →
    Trail_d I ω A H p x n → ∃ q, M.mem q N ∧ Start_d I ω A H p x n q
  stop : ∀ p, M.mem p A → M.mem p N → ∀ x, M.mem x S → ∀ n, M.mem n ω →
    (∃ q, Stop_d I ω A H p x n q) → ∃ q, M.mem q N ∧ Stop_d I ω A H p x n q

def Solves (I : kpair_convention_l.Interpretation M) (ω S A N D : M.Domain) : Prop :=
  M.MemberSubset D N ∧ ∀ p, M.mem p A → M.mem p N → ∀ t, M.mem t p →
    Miller.Split_d I ω p t → CanPave_d I ω S A D p t

/-- Select the label inside the hull, but take the union of labels
outside it. Only the options across the remaining children need to
be split. -/
theoremₛ pave_colour (hw : M.IsOmega ω) (pos : order) (m : aux)
    (closed : Reflects pairs ω S A H N) (hi : M.mem i ω)
    (hits : ∀ Y, M.mem Y N → InfiniteReal_d M ω Y → ∃ n, M.mem n Y ∧ M.mem i n ∧ M.mem n X)
    (law : ∀ q, M.mem q D ↔ M.mem q N ∧ Colour_d M ω A H X i q) :
    Solves pairs ω S A N D := by
  refine ⟨fun q h => ((law q).mp h).1,?_⟩
  intro p hp pn t ht split
  apply Classical.byContradiction
  intro bad
  have sub := (trees Z pos hp).2.1.1
  obtain_dep ⟨k,hk,r,hr,rp,tr,neg⟩ := bounded_tree Z hw pos m hp ht split bad (H := H) (by
    intro x xp fail
    apply child_bound Z hw pos m hp xp fail
    intro b hb large
    obtain_dep ⟨Y,yn,read⟩ := closed.options p hp pn x (sub x xp) b hb
    obtain_dep ⟨n,ny,ine,nx⟩ := hits Y yn ⟨fun n hn => ((read n).mp hn).1,by
      intro j hj
      obtain_dep ⟨n,hn,jn,go⟩ := large j hj
      exact ⟨n,(read n).mpr ⟨hn,go⟩,jn⟩⟩
    obtain_dep ⟨hn,a,ha,ba,v,vp,ext,yes⟩ := (read n).mp ny
    obtain_dep ⟨q,qn,hq,qp,stem,hit⟩ := closed.start p hp pn v (sub v vp) n hn yes
    exact ⟨a,ha,ba,v,vp,ext,q,hq,qp,stem,paved_self hq
      ((law q).mpr ⟨qn,.inr ⟨n,hn,ine,nx,hit⟩⟩)⟩)
  obtain_dep ⟨q,qn,hq,qp,stem,no⟩ := closed.stop p hp pn t (sub t ht) k hk ⟨r,hr,rp,tr,neg⟩
  exact bad ⟨q,hq,qp,stem,paved_self hq ((law q).mpr ⟨qn,.inl ⟨k,hk,no⟩⟩)⟩

theoremₛ pave_dense (hw : M.IsOmega ω) (pos : order) (m : aux)
    (ready : Ready pairs ω S A T N) (hn : M.mem H N) (dense : Dense_set_d M A T A H)
    (law : ∀ q, M.mem q D ↔ M.mem q N ∧ Barrier_d M S A H q) : Solves pairs ω S A N D := by
  refine ⟨fun q h => ((law q).mp h).1,?_⟩
  intro p hp pn t ht split
  obtain_dep ⟨r,hr,rp,tr,bar⟩ := pure Z hw pos m hp ht split dense
  obtain_dep ⟨q,qn,hq,qp,stem,hit⟩ := ready.refineTree t p H
    ((trees Z pos hp).2.1.1 t ht) pn hn ⟨r,hr,rp,tr,fun _ => bar⟩
  exact ⟨q,hq,qp,stem,paved_self hq ((law q).mpr ⟨qn,hit dense⟩)⟩

end Laver
end InfinitaryCombinatorics.CountableSupport
