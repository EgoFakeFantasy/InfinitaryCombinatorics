import MorassInjectionTests

/-! # Preserving the absence of injections on a collapsed layer

One extra parameter G contains a two-input obstruction for every
candidate graph in T. The larger ambient hull decodes the pair.
An injection in the image of T would pass exactly that test.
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

theoremₛ Failures_d.protect (g : Failures_d κ μ T G)
    (c : Chart Z ω U L X V N j) (a : Access Z U L X 8)
    (gx : M.mem G X) (t : Rd_entry_d T S j) (k : Rd_entry_d κ i j)
    (fix : FixedBy_d j μ) :
    ¬ ∃ f, M.mem f S ∧ M.IsSetInjectionFromTo (pairs Z) f i μ := by
  rintro ⟨f,fs,inj⟩
  obtain ⟨r,rt,e⟩ := c.pre t fs
  obtain ⟨_,w⟩ := (g r rt).1
  obtain ⟨_,px,u⟩ := a.right (by decide) gx (c.src e) w
  obtain ⟨x,xk,y,_,b,bad⟩ := (g r rt).2 _ u
  obtain ⟨xx,yx⟩ := a.kpair (by decide) px b
  obtain ⟨x',d⟩ := c.map xx
  obtain ⟨y',l⟩ := c.map yx
  obtain ⟨z,zm,m⟩ := inj.1.2.2 _ ((c.mem d k).mp xk)
  apply bad
  refine ⟨z,zm,(c.entry a (by decide) e d (fix _ zm)).mpr m,?_,?_⟩
  · intro w wm n
    exact Transitions.value_unique (fn0_of_function_l (ZF.modelsKP Z) inj.1)
      m ((c.entry a (by decide) e d (fix _ wm)).mp n)
  intro n
  exact (c.eq d l).mpr (inj.2 _ _ _ m ((c.entry a (by decide) e l (fix _ zm)).mp n))

theoremₛ layer_image (c : Chart Z ω U L X V N j)
    (floor : Floor_d (pairs Z) ω U X) (layer : Layer_d (pairs Z) ω δ T R)
    (t : Rd_entry_d T S j) : ∃ η D, Layer_d (pairs Z) ω η S D := by
  obtain ⟨Y,cut⟩ := slice_ex Z X T
  have f := floor.slice c.hw layer (c.tr _ (c.sub _ (c.src t))) cut
  obtain ⟨η,B,D,F,_,r,k⟩ := layer.condenses c.hw Y cut.right f
  obtain ⟨_,m,_⟩ := restrict_iso Z c.iso c.vt t cut
  have tr := Transitions.transitive_image c.iso c.vt t (layer.tr c.hw)
  obtain ⟨rfl,_⟩ := mc_map_unique_l (ZF.models_kpi_l Z) k.1.toMc_map_d m (r.tr c.hw) tr
  exact ⟨η,D,r⟩

end InfinitaryCombinatorics.Jensen.Morass
