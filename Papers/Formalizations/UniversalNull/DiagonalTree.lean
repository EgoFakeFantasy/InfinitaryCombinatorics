import Formalizations.UniversalNull.DiagonalAction
import Formalizations.UniversalNull.RandomRectTruth
import Formalizations.UniversalNull.RandomForcedTrace

/-! Read the spatial pullback on old clopen trees. The two actual
conditions may both be new positive measurable sets. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open Guardrail.Prediction
open YesMetaZFC.SetTheory.Internal

variable {Q f' g' : M.Domain}

theoremₛ extension_unique (p : Extends_d M w P f f') (q : Extends_d M w P f g')
    (a : M.IsSetFunctionFromTo pairs f' P P) (b : M.IsSetFunctionFromTo pairs g' P P) :
    f' = g' := by
  have sub {f g} (fn : M.IsSetFunctionFromTo pairs f P P)
      (incl : ∀ x y, ent x y f → ent x y g) : M.MemberSubset f g := by
    intro r hr
    obtain_dep ⟨x,y,rxy⟩ := fn.1.1 r hr
    obtain_dep ⟨s,sxy,hs⟩ := incl x y ⟨r,rxy,hr⟩
    exact (pairs).unique sxy rxy ▸ hs
  exact Z.1.eq_of_same_members _ _ fun r =>
    ⟨sub a (fun x y h => (q x y).mpr ((p x y).mp h)) r,
      sub b (fun x y h => (p x y).mpr ((q x y).mp h)) r⟩

variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
  (inj : Function.Injective ι) (all : ∀ q v, N₀.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)

include Z Z' inj all in
theoremₛ expanded_preimage (hw : M.IsOmega w) (py : pow P w) (twin : Twin_d pairs w P f g)
    (cl : Clopen_d M w P X) (pre : Pre_d M P f X Y)
    {P' h : N₀.Domain} (power : N₀.IsPowerSetOf P' (ι w))
    (fn : N₀.IsSetFunctionFromTo (pairing Z') h P' P')
    (ext : Extends_d N₀ (ι w) P' (ι f) h) (unif : Uniform_d N₀ (ι w) h) :
    ∃ U V, Expand_d N₀ (ι w) P' (ι X) U ∧ Expand_d N₀ (ι w) P' (ι Y) V ∧
      Clopen_d N₀ (ι w) P' U ∧ Clopen_d N₀ (ι w) P' V ∧ Pre_d N₀ P' h U V := by
  have law := checked_law Z Z' ι inj all hw py
  have dense := (law.2 P' power).1
  have old := check_twin Z Z' ι inj all twin
  obtain_dep ⟨U,eu,cu,trace,_⟩ := (law.2 P' power).2 (ι X) (check_clopen ι inj all cl)
  obtain_dep ⟨V,uv⟩ := pre_exists Z' P' h U
  have cv := pre_clopen Z' fn unif cu uv
  have ev : Expand_d N₀ (ι w) P' (ι Y) V := by
    apply expand_unique Z' law.1 dense cv
    intro y
    have sy : M.MemberSubset Y P := fun t h => ((pre t).mp h).1
    have sy' := (subset_iff ι inj all).mpr sy
    by_cases hy : N₀.mem y (ι P)
    · obtain_dep ⟨u,hu,rfl⟩ := (all P y).mp hy
      obtain_dep ⟨v,hv,e⟩ := twin.1.2.2 u hu
      have e' := (image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1 u v f).mp e
      have e'' := extends_entry Z' dense old.1 ext e'
      rw [and_iff_right hy,read_pre Z' fn uv e'',trace _ ((image_member_l ι inj all).mpr hv),
        image_member_l ι inj all,image_member_l ι inj all]
      exact read_pre Z twin.1 pre e
    exact ⟨fun h => (hy (sy' _ h)).elim,fun h => (hy h.1).elim⟩
  exact ⟨U,V,eu,ev,cu,cv,uv⟩

include Z Z' inj all in
theoremₛ spatial_tree (hw : M.IsOmega w) (py : pow P w) (twin : Twin_d pairs w P f g)
    (cl : Clopen_d M w P X) (pre : Pre_d M P f X Y)
    {P' A' T' H' s' t' : N₀.Domain} (fact : Factor_d (pairing Z') T' A' P')
    (act : Realizes_d (pairing Z') A' T' (ι f) H') (st : Entry_d N₀ s' t' H') :
    InsideTree_d N₀ A' (ι w) (ι X) s' ↔ InsideTree_d N₀ A' (ι w) (ι Y) t' := by
  have law := checked_law Z Z' ι inj all hw py
  obtain_dep ⟨w',hw',random,_⟩ := fact
  obtain_dep ⟨_,r,Q,h,hr,pq,fn,ext,pull⟩ := act
  have eq := Z'.1.eq_of_same_members w' (ι w)
    (fun x => ⟨hw'.2 _ law.1.1 x,law.1.2 _ hw'.1 x⟩)
  subst w'
  have eq := Z'.1.eq_of_same_members r (ι w) (fun x => ⟨hr.2 _ law.1.1 x,law.1.2 _ hr.1 x⟩)
  subst r
  have power := random.2.1.1
  have eq := Z'.1.eq_of_same_members Q P' (fun x => (pq x).trans (power x).symm)
  subst Q
  have dense := (law.2 P' power).1
  have old := check_twin Z Z' ι inj all twin
  obtain_dep ⟨h',a,both,ef,_⟩ := extend_twin Z' law.1 power dense old
  have eh := extension_unique Z' ef ext both.1 fn
  subst h'
  obtain_dep ⟨U,V,eu,ev,_,_,uv⟩ := expanded_preimage Z Z' ι inj all hw py twin cl pre power fn ext
    both.2.2.2.1
  obtain ⟨hs,ht,rel⟩ := (pull s' t').mp st
  have ss := ((random.1 s').mp hs).1.1
  have tt := ((random.1 t').mp ht).1.1
  have le := pre_incl Z' both ss rel uv
  exact ⟨fun h => ⟨ht,fun x hx => ((ev x).mp (le.mp
      (fun y hy => (eu y).mpr ⟨ss y hy,h.2 y hy⟩) x hx)).2⟩,
    fun h => ⟨hs,fun x hx => ((eu x).mp (le.mpr
      (fun y hy => (ev y).mpr ⟨tt y hy,h.2 y hy⟩) x hx)).2⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
