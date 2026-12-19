import MorassLocalElementarity
import MorassProtectedLayer

/-! # Moving between an ordinal and its micro layer

Birth of an ordinal decodes the carrier at exactly that index.
Conversely the ordinal query on a carrier recovers its index.
Both directions work below a partial schedule.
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

theoremₛ index_carrier (hw : M.IsOmega ω)
    (l : Layer_d (pairs Z) ω γ U L) (v : Layer_d (pairs Z) ω β V N)
    (cl : Floor_d (pairs Z) ω U X) (bx : M.mem β X)
    (bu : M.mem β U) : M.mem V X := by
  obtain ⟨T,R,i,x,y,b⟩ := l.birth hw bu
    (fun e => KP.mem_irrefl_d (ZF.modelsKP Z) β (v.1 _ e))
  obtain ⟨ξ,t⟩ := b.1.2
  obtain ⟨_,S,_,_,_,n,_⟩ := t.after (hw.isOrdinal (ZF.modelsKP Z))
  have bs := (n β).mpr ⟨i,x,y,b.2.2.1⟩
  have eq := (n.only Z (t.stage hw) bs v.ord).resolve_right b.2.1
  have tx := (cl.decode hw bx b).1
  subst ξ
  exact (t.unique v).1 ▸ tx

theoremₛ carrier_index (hw : M.IsOmega ω)
    (v : Layer_d (pairs Z) ω β V N)
    (cl : Floor_d (pairs Z) ω U X) (vu : M.mem V U) (vx : M.mem V X) :
    M.mem β X := by
  have g := v.stage hw
  obtain ⟨i,t,iv⟩ := g.tag Z hw 2
  have ix := cl.1 _ (Internal.num_mem_l Z.1 hw t)
  exact cl.eval hw (v.under vu) vx ix ix ix ⟨iv,iv,iv,draw_height Z g.2.2.2 t⟩

theoremₛ visible_layer (hw : M.IsOmega ω)
    (l : Layer_d (pairs Z) ω γ U L) (cl : Floor_d (pairs Z) ω U X)
    (xu : M.MemberSubset X U) (bx : M.mem β X)
    (wb : M.mem ω β) (lim : M.IsLimitOrdinal β) :
    ∃ V N Y, VisibleLayer Z ω U X β V N Y := by
  obtain ⟨V,N,v⟩ := layer_ex Z lim.1 (lim.1.transitive _ wb)
  obtain ⟨Y,h⟩ := slice_ex Z X V
  have bg := ((l.stage hw).2.2.2 β).mpr ⟨xu _ bx,lim.1⟩
  exact ⟨V,N,Y,hw,cl,v,wb,lim,v.mem l hw bg,index_carrier hw l v cl bx (xu _ bx),h⟩

theoremₛ indexed_layer_image (c : Chart Z ω U L X P S j)
    (v : Layer_d (pairs Z) ω β V N) (cl : Floor_d (pairs Z) ω U X)
    (map : Rd_entry_d V Q j) (bd : Rd_entry_d β δ j) :
    ∃ R, Layer_d (pairs Z) ω δ Q R := by
  obtain ⟨η,R,r⟩ := layer_image c cl v map
  have hw := c.hw
  have iso := c.iso
  have tp := c.vt
  have eq : η = δ := by
    apply Z.1.eq_of_same_members
    intro y
    constructor
    · intro m
      obtain ⟨yq,o⟩ := ((r.stage hw).2.2.2 y).mp m
      obtain ⟨x,e⟩ := iso.onto _ (tp _ (iso.function.bound_l map).2 _ yq)
      have xv := (iso.member _ _ _ _ e map).mpr yq
      exact (iso.member _ _ _ _ e bd).mp
        (((v.stage hw).2.2.2 _).mpr ⟨xv,c.pull _ _ e o⟩)
    intro m
    obtain ⟨x,e⟩ := iso.onto _ (tp _ (iso.function.bound_l bd).2 _ m)
    have xb := (iso.member _ _ _ _ e bd).mpr m
    exact ((r.stage hw).2.2.2 _).mpr
      ⟨(iso.member _ _ _ _ e map).mp ((v.stage hw).2.2.2.sub _ xb),
        Transitions.ordinal_image (ZF.modelsKP Z) iso tp e (v.ord.mem xb)⟩
  exact ⟨R,eq ▸ r⟩

end InfinitaryCombinatorics.Jensen.Morass
