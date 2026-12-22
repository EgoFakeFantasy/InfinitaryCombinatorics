import Formalizations.UniversalNull.PrefixNull

/-! A relative packing estimate for internal clopen families.
If the union costs at most 1/|E| and every member costs more than
1/|D|, then |E| times the number of disjoint members is at most |D|. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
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

variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w

theoremₛ relative_packing (hw : M.IsOmega w) (py : pow P w) (fb : fin B) (fe : fin E)
    (cl : ∀ X, M.mem X B → Clopen_d M w P X)
    (sep : ∀ X Y x, M.mem X B → M.mem Y B → M.mem x X → M.mem x Y → X = Y)
    (big : ∀ X, M.mem X B → ¬ Cost_d pairs w D X)
    (un : M.IsUnionOf C B) (small : Cost_d pairs w E C) :
    CantorMass.Upper_d pairs E B D := by
  obtain_dep ⟨k,hk,dec⟩ := decide_family Z hw fb cl
  obtain_dep ⟨l,hl,after⟩ := small
  obtain_dep ⟨m,hm,km,lm⟩ := join_nat Z hw hk hl
  obtainₛ U,pu := ⟪𝒫(m)⟫
  obtain_dep ⟨X,wx⟩ := words Z m C
  obtain_dep ⟨R,ex,le⟩ := after m hm lm U X pu wx
  obtainₛ A,bu := ⟪B × U⟫ using pairs
  obtainₛ S,dx := ⟪D × X⟫ using pairs
  have many : card A S := by
    obtainₛ W,bx := ⟪B ∪ X⟫
    obtainₛ H,_rel,read := ⟪i,x ∈ W | x ∈ i⟫ using pairs
    obtain_dep ⟨F,seen,_,tag⟩ := tags Z bu
    obtain_dep ⟨G,edge,part⟩ := slices Z dx B H
    apply CantorMass.pieces Z (I := B) (H := F) (K := G)
    · intro a ha
      obtain_dep ⟨i,hi,x,_,key⟩ := (bu a).mp ha
      exact ⟨i,hi,seen a i x ha key⟩
    · intro i j v hi hj hv iv jv
      obtain_dep ⟨d,_,x,_,key⟩ := (dx v).mp hv
      exact sep i j x hi hj (((read i x).mp ((edge i hi v d x hv key).mp iv)).2.2)
        (((read j x).mp ((edge j hj v d x hv key).mp jv)).2.2)
    intro i hi Y T ty tt
    obtainₛ L,cut := ⟪x ∈ X | entry_sat_l(i,x,H)⟫
    have wl : Words_d M m i L := by
      intro x
      refine (cut x).trans ⟨fun h => ⟨((read i x).mp h.2).2.2,((wx x).mp h.1).2⟩,?_⟩
      rintro ⟨xi,xm⟩
      have xx := (wx x).mpr ⟨(un x).mpr ⟨i,hi,xi⟩,xm⟩
      exact ⟨xx,(read i x).mpr ⟨(bx i).mpr (.inl hi),(bx x).mpr (.inr xx),xi⟩⟩
    exact trans Z (tag i hi Y ty).2 (down Z (large_words Z hw py hm
      (later (dec i hi) km) pu wl (big i hi)) (part i hi T L tt cut))
  obtainₛ I,eb := ⟪E × B⟫ using pairs
  obtainₛ J,iu := ⟪I × U⟫ using pairs
  obtainₛ K,du := ⟪D × U⟫ using pairs
  obtainₛ L,ea := ⟪E × A⟫ using pairs
  obtainₛ Q,es := ⟪E × S⟫ using pairs
  obtainₛ V,dr := ⟪D × R⟫ using pairs
  refine ⟨I,eb,divide_right Z hw (ZF.finite_product_l pairs zf hw fe fb eb)
    (small_words Z hw hm pu) ((pu m).mpr (fun _ h => h)) iu du ?_⟩
  exact trans Z (assoc Z eb iu bu ea) (trans Z (product Z ea es (CantorMass.refl Z E) many)
    (trans Z (commute Z dx es ex dr) (product Z dr du (CantorMass.refl Z D) le)))

theoremₛ cancel_precision (hw : M.IsOmega w) (py : pow P w)
    (hn : M.mem n w) (hk : M.mem k w) (hr : M.mem r w)
    (nr : plus m n r) (kr : plus l k r)
    (pd : pow D m) (pe : pow E l) (pu : pow U n) (pk : pow K k)
    (fb : fin B) (le : CantorMass.Upper_d pairs E B D) :
    CantorMass.Upper_d pairs K B U := by
  obtainₛ R,pr := ⟪𝒫(r)⟫
  obtainₛ V,ur := ⟪U × R⟫ using pairs
  obtainₛ S,kr' := ⟪K × R⟫ using pairs
  obtainₛ A,kb := ⟪K × B⟫ using pairs
  obtainₛ Y,ar := ⟪A × R⟫ using pairs
  obtainₛ W,br := ⟪B × R⟫ using pairs
  obtainₛ J,kw := ⟪K × W⟫ using pairs
  obtainₛ H,bs := ⟪B × S⟫ using pairs
  obtainₛ X,sb := ⟪S × B⟫ using pairs
  obtain_dep ⟨C,eb,cd⟩ := le
  have dv := (power_count Z hw py hn hr nr pu pr pd ur).2
  have se := (power_count Z hw py hk hr kr pk pr pe kr').1
  refine ⟨A,kb,divide_right Z hw (ZF.finite_product_l pairs zf hw (small_words Z hw hk pk) fb kb)
    (small_words Z hw hr pr) ((pr r).mpr (fun _ h => h)) ar ur ?_⟩
  exact trans Z (assoc Z kb ar br kw) (trans Z (commute Z br kw kr' bs)
    (trans Z (swap Z bs sb) (trans Z (product Z sb eb se (CantorMass.refl Z B))
      (trans Z cd dv))))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
