import RandomStates

/-! Pure barriers shared by the two tree forcings. -/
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

/-- The auxiliary Miller order supplies comparison and fusion.
In the second case skipping any splitting level is prohibited. -/
structure Trees (M : Structure.{u}) (w S A T B : M.Domain) : Prop where
  sub : M.MemberSubset A B
  le : ∀ p q, Entry_d M p q T ↔ M.mem p A ∧ M.mem q A ∧ M.MemberSubset p q
  kind : A = B ∨ TreeFactor.TreeOrder_d (M := M) Laver.test w A T S

theorem miller (m : aux) : Trees M w S B R B := ⟨fun _ h => h,m.2.2.2,.inl rfl⟩

theorem laver (hw : M.IsOmega w) (m : aux) (pos : order) :
    Trees M w S A T B :=
  ⟨fun _ h => Laver.forget Z hw pos m h,pos.2.2.2,.inr pos⟩

/-- Enter the required dense set before choosing a splitting node in
the Miller case. In the Laver case use pure decision at the immediate
child. In both cases everything is comparable to the new node. -/
theoremₛ barrier (hw : M.IsOmega w) (m : aux) (trees : Trees M w S A T B)
    (hp : M.mem p A) (split : Miller.Split_d pairs w p t)
    (up : M.mem u p) (tu : M.MemberSubset t u) (dense : Dense_set_d M A T A Y) :
    ∃ s q, M.mem q A ∧ M.mem s q ∧ Miller.Split_d pairs w q s ∧
      Miller.Narrow_d M p s q ∧ M.MemberSubset u s ∧ (A = B ∨ u = s) ∧
      Laver.Barrier_d M S A Y q := by
  rcases trees.kind with eq | pos
  · subst A
    obtain_dep ⟨a,ha,narrow⟩ := Miller.cone Z hw m hp up
    obtain_dep ⟨d,da,dy⟩ := dense.2 a ha (fun e => KP.mem_irrefl_d kp B (e ▸ ha))
    have hd := da.1
    have sub := ((trees.le d a).mp da.2.2).2.2
    have tr := (m.2.1 d).mp hd
    obtain_dep ⟨o,ho,_⟩ := tr.2.1
    have ud := Miller.reaches Z hw m hd ho (((m.2.1 p).mp hp).1.1 u up)
      (fun z hz _ => narrow.2 z (sub z hz))
    obtain_dep ⟨s,hs,us,fork⟩ := tr.2.2 u ud
    obtain_dep ⟨q,hq,cut⟩ := Miller.cone_exact Z hw m hd hs
    have qd : M.MemberSubset q d := fun z hz => ((cut z).mp hz).1
    refine ⟨s,q,hq,(cut s).mpr ⟨hs,.inl fun _ e => e⟩,?_,
      ⟨Miller.go qd (Miller.go sub narrow.1),fun z hz => ((cut z).mp hz).2⟩,us,.inl rfl,?_⟩
    · intro i hi
      obtain_dep ⟨j,hj,ij,v,hv,sv⟩ := fork i hi
      exact ⟨j,hj,ij,v,(cut v).mpr ⟨hv,.inr (Fseq_end_d.subset_l pairs sv)⟩,sv⟩
    intro r _ tall
    obtain_dep ⟨x,hx⟩ := tall.1
    exact ⟨x,hx,d,hd,dy,fun z hz _ => qd z hz⟩
  obtain_dep ⟨q,hq,sub,stem,bar⟩ := Laver.pure Z hw pos m hp up
    (Laver.fork Z hw pos m hp split u up tu) dense
  exact ⟨u,q,hq,stem.1,stem.2.2 u stem.1 (fun _ e => e),⟨sub,stem.2.1⟩,
    fun _ e => e,.inr rfl,bar⟩

include Z in
theoremₛ common_dense (trees : Trees M w S A T B)
    (a : Dense_set_d M A T A X) (b : Dense_set_d M A T A Y) :
    ∃ U, Dense_set_d M A T A U ∧ M.MemberSubset U Y ∧
      ∀ q, M.mem q U → ∃ d, M.mem d A ∧ M.mem d X ∧ M.MemberSubset q d := by
  obtainₛ U,cut := ⟪q ∈ Y | ∃ d ∈ A, d ∈ X ∧ q ⊆ d⟫
  refine ⟨U,⟨fun q h => b.1 q ((cut q).mp h).1,?_⟩,
    fun q h => ((cut q).mp h).1,fun q h => ((cut q).mp h).2⟩
  intro p hp ne
  obtain_dep ⟨d,dp,dx⟩ := a.2 p hp ne
  obtain_dep ⟨q,qd,qy⟩ := b.2 d dp.1 dp.2.1
  have sub := ((trees.le q d).mp qd.2.2).2.2
  exact ⟨q,⟨qd.1,qd.2.1,(trees.le q p).mpr ⟨qd.1,hp,
    Miller.go sub ((trees.le d p).mp dp.2.2).2.2⟩⟩,(cut q).mpr ⟨qy,d,dp.1,dx,sub⟩⟩

end RandomTree
end InfinitaryCombinatorics.CountableSupport
