import MorassBoundImage

/-! # Recovering the first location from a smaller generator

An i-generated image cannot have a fixed point above i. Bounds
reflected at the empty cut exclude earlier carriers. Bounds before
active instructions exclude proper cuts on this carrier.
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

theoremₛ ReflectedBounds_d.lower (h : ReflectedBounds_d (pairs Z) ω D R t δ V)
    (H : Hierarchy Z ω A) (g : Level_d A V N D R F)
    (o : M.IsOrdinal δ) (sub : M.MemberSubset δ V) :
    Lower_d (pairs Z) ω A δ V := by
  rintro P pv ⟨_,L,B,W,E,l,p,y,fp,pp,loss⟩
  obtainₛ q, add := ⟪p ∪ {P}⟫
  have v := H.good g
  have qv : M.MemberSubset q V := fun x m => ((add x).mp m).elim
    (fun xp => v.tr P pv _ (pp _ xp)) (fun eq => eq.symm ▸ pv)
  obtainₛ r, empty := ⟪∅[M]⟫
  obtain ⟨b,bd,yb,bv,f⟩ := h q (ZF.finite_insert_l (pairs Z) Z v.hw fp add) qv
    y loss.1 (sub _ loss.1) r (.inl empty)
  obtain ⟨Y,d⟩ := (v.toBasis.cut (t := r) (fun x m => (empty x m).elim)).hull
    (sub_comp (o.transitive _ bd) sub) qv qv
  have qy := d.2.1.2.1
  have py : M.MemberSubset p Y := fun x xp => qy _ ((add x).mpr (.inl xp))
  have cl := H.down l g pv d.1 d.2.1.2.2.2.1 (qy _ ((add P).mpr (.inr rfl)))
  exact loss.2 b bd ((o.mem bd).transitive _ yb)
    ⟨Y,⟨d.2.1.1,py,py,cl⟩,d.fix_iff.mp f⟩

theoremₛ ReflectedBounds_d.location (h : ReflectedBounds_d (pairs Z) ω D R t δ V)
    (H : Hierarchy Z ω A) (g : Level_d A V N D R F) (cut : Seg_d R F t)
    (o : M.IsOrdinal δ) (sub : M.MemberSubset δ V)
    (id' : M.mem i δ) (gen : Generates_d (pairs Z) ω V D t i m) :
    Location_d (pairs Z) ω A δ V N D R F t := by
  have mv := gen.2.2.1.2.1
  refine ⟨g,sub,h.lower H g o sub,cut,⟨m,i,gen.1,mv,id',?_⟩,
    h.prior ((H.good g).toBasis.cut cut.1) o sub⟩
  rintro b bd ib ⟨Y,c,a⟩
  have vy := gen.2.2.2 Y ⟨sub_comp ib c.1,c.2⟩
  exact KP.mem_irrefl_d (ZF.modelsKP Z) b (a _ bd (vy _ (sub _ bd)))

theoremₛ trace_location (H : Hierarchy Z ω A)
    (cc : Condensed Z ω U B W s κ p X i V D R t m j)
    (rel : Respects_d j L N)
    (std : Standard_d (pairs Z) ω U L B s κ p)
    (g : Level_d A V N D R F) (cut : Seg_d R F t)
    (tr : OrdinalTrace_d j V β δ) (o : M.IsOrdinal δ) (id' : M.mem i δ)
    (bounds : ReflectedBounds_d (pairs Z) ω B W s β X) :
    Location_d (pairs Z) ω A δ V N D R F t ∧ Standard_d (pairs Z) ω V N D t i m := by
  have h := bounds.image cc.src.hw cc.sy cc.base cc.tv cc.hull.2.1.2.2.2.1
    cc.hull.2.1.2.2.2.2 tr (copies_all cc.sy.iso)
  have m₀ := cc.standard rel (sub_id _) std
  exact ⟨h.location H g cut o tr.1 id' m₀.1,m₀⟩

end InfinitaryCombinatorics.Jensen.Morass
