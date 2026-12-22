import Formalizations.UniversalNull.TrialSlice

/-! The conditional counts add over a disjoint binary partition of
the conditioning event. No measurability or limiting assertion is used. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh
open Average Forest
namespace Disintegration
open Pricing
variable {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}
variable {Z₀ M₀ N₀ B₀ T₀ R₀ W₀ W₁ w₀ w₁ β γ δ σ τ : M.Domain}

theoremₛ image_join (src : BooleanZF.Cba_d pairs B S z) (dst : BooleanZF.Cba_d pairs A R o)
    (emb : BooleanZF.Cbh_d pairs B S z A R o L)
    (xx : ent X x L) (yy : ent Y y L) (aa : ent W a L)
    (join : BooleanZF.Join_d pairs B S X Y W) : BooleanZF.Join_d pairs A R x y a := by
  obtainₛ G,cut := ⟪s ∈ B | s = X ∨ s = Y⟫
  have sub : M.MemberSubset G B := fun _ h => ((cut _).mp h).1
  have xg := (cut X).mpr ⟨emb.function.input_mem_of_pairMember xx,.inl rfl⟩
  have yg := (cut Y).mpr ⟨emb.function.input_mem_of_pairMember yy,.inr rfl⟩
  have sup : BooleanZF.Bsup_d pairs B S G W := by
    obtain ⟨l,r⟩ := (join.2 _ join.1).mp (src.order.refl _ join.1)
    refine ⟨join.1,?_,fun d hd all => (join.2 _ hd).mpr ⟨all _ xg,all _ yg⟩⟩
    intro i hi
    exact ((cut i).mp hi).2.elim (fun e => e.symm ▸ l) (fun e => e.symm ▸ r)
  obtain ⟨up,lo⟩ := emb.sup _ _ _ sub sup aa
  have ha := emb.function.output_mem_of_pairMember aa
  refine ⟨ha,?_⟩
  intro b hb
  constructor
  · intro ab
    exact ⟨dst.order.trans _ _ _ (emb.function.output_mem_of_pairMember xx) ha hb (up _ _ xg xx) ab,
      dst.order.trans _ _ _ (emb.function.output_mem_of_pairMember yy) ha hb (up _ _ yg yy) ab⟩
  rintro ⟨xb,yb⟩
  apply lo b hb
  intro i j hi ij
  rcases ((cut i).mp hi).2 with rfl|rfl
  · exact emb.function.1.2 _ _ _ xx ij ▸ xb
  exact emb.function.1.2 _ _ _ yy ij ▸ yb

theoremₛ vote_at (panel : Panel_d pairs A R o J F) (ju : ent j U F) (x : M.Domain) :
    Vote_d M F x j ↔ M.mem x U := by
  obtain ⟨_,_,ff,_⟩ := panel
  exact ⟨fun ⟨W,jw,xw⟩ => ff.1.2 _ _ _ jw ju ▸ xw,fun h => ⟨U,ju,h⟩⟩

theoremₛ partition (alg : Birth.Algebra_d pairs A R o) (panel : Panel_d pairs A R o J F)
    (hx : M.mem x A) (hy : M.mem y A) (dis : BooleanZF.Meet_d pairs A R x y o)
    (add : BooleanZF.Join_d pairs A R x y a) (dj : M.MemberSubset D J)
    (sx : Slice_d M F x D X) (sy : Slice_d M F y D Y) (sa : Slice_d M F a D W) :
    M.IsDisjoint X Y ∧ M.IsUnionOfTwo W X Y := by
  obtain ⟨P,pw,ff,states⟩ := panel
  have vote {j U} (ju : ent j U F) (x : M.Domain) :=
    vote_at Z (A := A) (R := R) (o := o) (J := J) ⟨P,pw,ff,states⟩ ju x
  constructor
  · rintro i ⟨ix,iy⟩
    obtain ⟨id,vx⟩ := (sx _).mp ix
    obtain ⟨U,_,iu⟩ := ff.2.2 _ (dj i id)
    have st := states i U iu
    exact st.1.2.1 ((st.2.2.1 x hx y hy o dis).mpr
      ⟨(vote iu x).mp vx,(vote iu y).mp ((sy i).mp iy).2⟩)
  intro i
  rw [sa i,sx i,sy i,← and_or_left]
  refine and_congr_right fun id => ?_
  obtain ⟨U,_,iu⟩ := ff.2.2 _ (dj i id)
  rw [vote iu a,vote iu x,vote iu y]
  exact state_join Z alg (states _ _ iu) hx hy add

theoremₛ votes_add (hw : M.IsOmega w) (F x : M.Domain)
    (fx : fin X) (fy : fin Y) (fw : fin W) (dis : M.IsDisjoint X Y)
    (un : M.IsUnionOfTwo W X Y) :
    votes Z hw F x fw = votes Z hw F x fx + votes Z hw F x fy := by
  obtain ⟨X',sx⟩ := slice_exists Z F x X
  obtain ⟨Y',sy⟩ := slice_exists Z F x Y
  obtain ⟨W',sw⟩ := slice_exists Z F x W
  rw [votes_eq Z hw fx sx,votes_eq Z hw fy sy,votes_eq Z hw fw sw]
  refine size_add _ _ (fun j h => dis j ⟨slice_sub sx j h.1,slice_sub sy j h.2⟩) ?_ _
  intro j
  rw [sw j,sx j,sy j,un j,or_and_right]

theoremₛ ratio_iff {hw : M.IsOmega w} (n : Mesh Z hw) (fd : fin D) (sy : Slice_d M F y D Y) :
    Ratio_d pairs F n.val x y D ↔ size Z hw (slice_fin Z fd sy) ≤
      n * votes Z hw F x (slice_fin Z fd sy) := by
  rw [← rate_iff Z n]
  exact ⟨fun h => h _ sy,fun h W sw => slice_unique Z sy sw ▸ h⟩

end Disintegration
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
