import MorassLocalInjection

/-! # Layers with injections into the height

A single formula on a layer says that its ordinals have no last
member and each injects into the distinguished ordinal. The ambient
reading uses actual injections belonging to that layer.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

open YesMetaZFC.SetTheory.Internal

variable (I : kpair_convention_l.Interpretation M) in

set_predicate SmallLayer_d / smallLayerMorass_m (ω κ β) in M using I :=
  ⟪κ ∈ β ∧ Formula.satisfies_isLimitOrdinal_iff(β) ∧
    ∃ V N, Layer_d(ω,β,V,N) ∧
      ∀ t ∈ β, ∃ f ∈ V, Formula.satisfies_isInjectionFromTo_iff(f,t,κ)⟫

def layerTest : Formula 1 1 :=
  .forallE <| .imp (Formula.isOrdinal .newest) <| .conj
    (.existsE (.conj (Formula.isOrdinal .newest) (.mem (.bound 1) .newest)))
    (.existsE (Formula.isInjectionFromTo kpair_convention_l .newest (.bound 1) (.bound 2)))

theoremₛ layerTest_closed : layerTest.FreeClosed := by
  simp -implicitDefEqProofs [layerTest, Definitional.Formula.FreeClosed]

theoremₛ layerTest_iff (hw : M.IsOmega ω) (l : Layer_d (pairs Z) ω β V N)
    (kb : M.mem κ β) (ne : Nonempty {x // M.mem x V})
    (ρ : Env (rt_model_l V ne) 1) (key : (ρ.bound 0).val = κ) :
    Formula.satisfies ρ layerTest ↔ SmallLayer_d (pairs Z) ω κ β := by
  have tr := l.tr hw
  have height := (l.stage hw).2.2.2
  simp only [layerTest, Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    Formula.satisfies_conj_iff,Formula.satisfies_exists_iff,Formula.satisfies_isOrdinal_iff,
    rt_ordinal_iff_l tr ne (ZF.modelsKP Z),Formula.satisfies_mem_iff,
    rt_injection_formula_l tr ne Z.1 (KP.exists_pair (ZF.modelsKP Z)),
    Definitional.Term.eval_newest]
  constructor
  · intro h
    refine ⟨kb,⟨l.ord,⟨κ,kb⟩,?_⟩,V,N,l,?_⟩
    · intro t tb
      obtain ⟨tv,o⟩ := (height t).mp tb
      obtain ⟨a,b,m⟩ := (h ⟨t,tv⟩ o).1
      exact ⟨a.val,(height _).mpr ⟨a.property,b⟩,m⟩
    intro t tb
    obtain ⟨tv,o⟩ := (height t).mp tb
    obtain ⟨f,d⟩ := (h ⟨t,tv⟩ o).2
    change M.IsSetInjectionFromTo (pairs Z) f.val t (ρ.bound 0).val at d
    exact ⟨f.val,f.property,key ▸ d⟩
  rintro ⟨_,lim,W,P,k,all⟩ t o
  have tb := (height _).mpr ⟨t.property,o⟩
  obtain ⟨a,ab,ta⟩ := lim.2.2 _ tb
  obtain ⟨av,ao⟩ := (height _).mp ab
  obtain ⟨f,fw,d⟩ := all _ tb
  have eq := (l.unique k).1
  refine ⟨⟨⟨a,av⟩,ao,ta⟩,⟨f,eq.symm ▸ fw⟩,?_⟩
  change M.IsSetInjectionFromTo (pairs Z) f t.val (ρ.bound 0).val
  exact key.symm ▸ d

theoremₛ VisibleLayer.small_iff (ctx : VisibleLayer Z ω U X γ V N Y)
    (l : Layer_d (pairs Z) ω τ U L) (c : Chart Z ω U L X P S j)
    (wk : M.mem ω κ) (kb : M.mem κ β) (bg : M.mem β γ)
    (ki : Rd_entry_d κ i j) (bd : Rd_entry_d β δ j) :
    SmallLayer_d (pairs Z) ω κ β ↔ SmallLayer_d (pairs Z) ω i δ := by
  have iso := c.iso
  have bo := ctx.lim.1.mem bg
  obtain ⟨A,R,a⟩ := layer_ex Z bo (bo.transitive _ (bo.transitive _ kb _ wk))
  have bx := (iso.function.bound_l bd).1
  have av := a.mem ctx.layer ctx.hw bg
  have ax := index_carrier ctx.hw l a ctx.floor bx (c.sub _ bx)
  obtain ⟨D,_,ad⟩ := iso.function.2.1 A ax
  obtain ⟨R',d⟩ := indexed_layer_image c a ctx.floor ad bd
  have ka := (a.stage ctx.hw).2.2.2.sub _ kb
  have id' := (iso.member _ _ _ _ ki bd).mp kb
  have m := (d.stage ctx.hw).2.2.2.sub _ id'
  let ha : Nonempty {x // M.mem x A} := ⟨⟨κ,ka⟩⟩
  let hd : Nonempty {x // M.mem x D} := ⟨⟨i,m⟩⟩
  let ρ : Env (rt_model_l A ha) 1 := ⟨fun _ => ⟨κ,ka⟩,fun _ => ⟨κ,ka⟩⟩
  let η : Env (rt_model_l D hd) 1 := ⟨fun _ => ⟨i,m⟩,fun _ => ⟨i,m⟩⟩
  exact (layerTest_iff ctx.hw a kb ha ρ rfl).symm.trans
    ((ctx.elementary iso c.vt ad av (a.tr ctx.hw) ha hd layerTest layerTest_closed
      ρ η (fun _ => ki)).trans (layerTest_iff ctx.hw d id' hd η rfl))

theoremₛ SmallLayer_d.fill (sm : SmallLayer_d (pairs Z) ω κ β)
    (ctx : VisibleLayer Z ω U X γ V N Y) (l : Layer_d (pairs Z) ω τ U L)
    (xu : M.MemberSubset X U) (bg : M.mem β γ) (bx : M.mem β X)
    (kx : M.mem κ X) (sub : M.MemberSubset κ X)
    (tb : M.mem t β) (tx : M.mem t X) : M.MemberSubset t X := by
  obtain ⟨kb,_,A,R,a,all⟩ := sm
  obtain ⟨f,fa,inj⟩ := all _ tb
  have ax := index_carrier ctx.hw l a ctx.floor bx (xu _ bx)
  have ay := (ctx.cut _).mpr ⟨ax,a.mem ctx.layer ctx.hw bg⟩
  have height := (a.stage ctx.hw).2.2.2
  exact ctx.downward ay (a.tr ctx.hw) (height.sub _ tb) (height.sub _ kb)
    tx kx sub fa inj

end InfinitaryCombinatorics.Jensen.Morass
