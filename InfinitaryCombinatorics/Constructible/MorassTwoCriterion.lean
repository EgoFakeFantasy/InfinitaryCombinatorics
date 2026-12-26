import InfinitaryCombinatorics.Constructible.MorassTwoFinalRow
import MorassTwoCriterion

/-! # Two-way reduction in the original proof kernel

Internal induction and cardinal arithmetic let us interpret the
terminal construction in every model of ZFC. Bounded pieces suffice
without any assumption on the model's external well-foundedness.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Morass
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.MorassTwo
open InfinitaryCombinatorics.MorassTwo

universe u v
variable {M : Structure.{v}} {D : M.Domain}
variable {E : Coordinates M} {H θ : E.Axis.{u}}

namespace Drawing

theorem fill {J : E.Axis.{u}} [OrderTop H.ToType] (C : Drawing E D H θ)
    {w U V : M.Domain} (base : Base E.zf w (E.val J))
    (ht : M.IsHartogsNumber (pairs E.zf) (E.point (⊤ : H.ToType)) (E.val J))
    (p : Proper_d (pairs E.zf) D U V (E.val J) (E.point (⊤ : H.ToType))) :
    ∃ T F, Append_d U (E.val J) T (E.point (⊤ : H.ToType)) F ∧
      Upper_d (pairs E.zf) (E.val J) (E.point (⊤ : H.ToType)) D T := by
  obtain ⟨l,top⟩ := base.next ht
  have kh := (E.ordinal H).transitive _ (E.point_mem (⊤ : H.ToType)) _ l
  have bound i (ik : M.mem i (E.val J)) w A (c : Cell_d U i w A) : M.mem w (E.val H) :=
    (E.ordinal H).transitive _ kh _ (p.2.1 i ik w A c)
  obtain ⟨S,B⟩ := (C.stages_iff (J := J) bound).mp p.1.1
  obtain ⟨_,r⟩ := repeated base ht p.2.1 D V
  have room := B.room p.1 top.lim r
  obtain ⟨_,K,P⟩ := space E.zf D (E.val H)
  obtain ⟨F,T,L⟩ := last_table E.zf D U V (E.val J) (E.point (⊤ : H.ToType)) K
  obtain ⟨_,_,s⟩ := KP.ordinal_successor_l (ZF.modelsKP E.zf) base.ord
  let _ := B.lifting
  let _ := B.separation
  let _ := C.preimages
  let _ := E.unbounded base.lim
  have table := B.terminal_table p.1 room P L s
  exact ⟨T,F,L.add,L.upper p s (ReadsFamily.write (C := C) (J := E.extend J s)
    (S := (B.coordAtlas p.1).assemble room C.rows_nonempty) table)⟩

end Drawing
end InfinitaryCombinatorics.Constructible

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

open InfinitaryCombinatorics.Constructible

theoremₛ Proper_d.fill (p : Proper_d (pairs Z) D U V κ θ) (base : Base Z ω κ)
    (ht : M.IsHartogsNumber (pairs Z) θ κ) (s : M.SuccessorOf H θ) (d : Diagram_d D H) :
    ∃ T F, Append_d U κ T θ F ∧ Upper_d (pairs Z) κ θ D T := by
  let E : Coordinates M := ⟨Z⟩
  have ctx : Stage Z D H := ⟨KP.successor_isOrdinal (ZF.modelsKP Z) ht.1 s,d⟩
  obtain ⟨Y,o,t⟩ := label_space ctx
  obtain ⟨J,rfl⟩ := E.axis_of_ordinal base.ord
  obtain ⟨X,rfl⟩ := E.axis_of_ordinal ht.1
  obtain ⟨Y',rfl⟩ := E.axis_of_ordinal o
  let H' := E.extend X s
  let _ : OrderTop H'.ToType := E.addTop X s
  have rows : RowDomain E D H' Y' := ⟨ctx,fun i => t _ (E.point_mem i)⟩
  exact rows.picture.fill (J := J) base ht p

theoremₛ fill_models (h : M.Models ZFC) : M.SatisfiesSentence fill := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoFill_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ θ H D U V hw wk reg ht s d p
  exact p.fill ⟨h,hw,wk,reg⟩ ht s d

theoremₛ fill_derives : Derives ZFC fill :=
  of_models (.zf .extensionality) fun _ => fill_models

theoremₛ fill_in_L_derives : Derives ZF (inL fill) :=
  in_L _ fun _ h => fill_models (js_zfc_l (lZF h) (h.2 _ .constructible))

theoremₛ reduced (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ) :
    BoundedSystem_d (pairs Z) κ θ μ D ↔ ∃ T, System_d (pairs Z) κ θ μ D T := by
  constructor
  · rintro ⟨d,l,_,_,p⟩
    obtain ⟨_,s,u⟩ := d.1
    obtain ⟨T,_,_,e⟩ := p.fill base ht s u
    exact ⟨T,d,l,e⟩
  rintro ⟨T,d,l,u⟩
  exact ⟨d,l,T,u.proper base.lim⟩

theoremₛ reduction_models (h : M.Models ZFC) : M.SatisfiesSentence reduction := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoReduction_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ θ μ D hw wk reg ht
  exact reduced ⟨h,hw,wk,reg⟩ ht

theoremₛ reduction_derives : Derives ZFC reduction :=
  of_models (.zf .extensionality) fun _ => reduction_models

theoremₛ reduction_in_L_derives : Derives ZF (inL reduction) :=
  in_L _ fun _ h => reduction_models (js_zfc_l (lZF h) (h.2 _ .constructible))

theoremₛ bounded_iff_statement (h : M.Models ZFC) :
    M.SatisfiesSentence boundedStatement ↔ M.SatisfiesSentence statement := by
  let Z := ZFC.models_zf_l h
  rw [boundedStatement_iff Z,statement_iff Z]
  constructor
  · intro p ω κ θ μ hw unc reg ht hm
    obtain ⟨D,u⟩ := p ω κ θ μ hw unc reg ht hm
    exact ⟨D,(reduced ⟨h,hw,unc.2,reg⟩ ht).mp u⟩
  intro p ω κ θ μ hw unc reg ht hm
  obtain ⟨D,T,u⟩ := p ω κ θ μ hw unc reg ht hm
  exact ⟨D,(reduced ⟨h,hw,unc.2,reg⟩ ht).mpr ⟨T,u⟩⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
