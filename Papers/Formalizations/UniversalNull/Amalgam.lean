import Formalizations.UniversalNull.Insertion
import Formalizations.UniversalNull.Fixed
import Formalizations.UniversalNull.Mixture

/-! Two Boolean algebras sharing their fixed algebra. Projection in both
directions agrees with the two successive joins of support events. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M

section
variable (I : kpair_convention_l.Interpretation M)
set_predicate SupportsProjection_d / supportsProjection_m (A R B S G U F p) in M using I :=
  ⟪∃ h, Formula.satisfies_isFunctionFromTo_iff(h,A,B) ∧
    ∀ a u, entry_sat_l(a,u,p) → ∀ e, entry_sat_l(a,e,h) →
      join_sat_l(B,S,F,a,e) ∧ mixed_sat_l(A,R,B,S,G,U,a,e,u)⟫

variable (hE : Extensional M)
set_predicate Amalgam_d / amalgam_m () bound in M using I, hE :=
  ⟪∀ A R B S z U F G, BooleanZF.cba_sat_l(A,R,z) → BooleanZF.cba_sat_l(B,S,z) →
    action_sat_l(A,R,F,U) → action_sat_l(B,S,G,U) →
    (∀ a ∈ U, ∀ b ∈ U, entry_sat_l(a,b,R) ↔ entry_sat_l(a,b,S)) →
    ∃ C P D V I₀ T q g L W l,
      positivePart_sat_l(A,R,z,C,P) ∧ positivePart_sat_l(B,S,z,D,V) ∧
      positivePart_sat_l(U,S,z,I₀,T) ∧
      cond_order_sat_l(C,P,C) ∧ cond_order_sat_l(D,V,D) ∧ cond_order_sat_l(I₀,T,I₀) ∧
      projection_sat_l(C,P,I₀,T,q) ∧ projection_sat_l(D,V,I₀,T,g) ∧
      (∀ X, localFamily_sat_l(A,R,B,S,z,U,X) → SupportsProjection_d(A,R,B,S,G,U,X,q)) ∧
      (∀ Y, localFamily_sat_l(B,S,A,R,z,U,Y) → SupportsProjection_d(B,S,A,R,F,U,Y,g)) ∧
      grid_sat_l(D,V,C,P,g,q,L,W) ∧ cond_order_sat_l(L,W,L) ∧
      refines_sat_l(D,V,C,P,I₀,T,g,q,L) ∧ projection_sat_l(L,W,D,V,l) ∧
      (∀ t b, entry_sat_l(t,b,l) ↔ t ∈ L ∧ ∃ a, kpair_sat_l(t,b,a)) ∧
      ∀ H J p, cond_order_sat_l(H,J,H) → projection_sat_l(H,J,D,V,p) →
        ∃ r N O E K f, projection_sat_l(H,J,I₀,T,r) ∧
          (∀ h u, entry_sat_l(h,u,r) ↔ ∃ b, entry_sat_l(h,b,p) ∧ entry_sat_l(b,u,g)) ∧
          grid_sat_l(H,J,C,P,r,q,N,O) ∧ grid_sat_l(H,J,L,W,p,l,E,K) ∧
          cond_order_sat_l(N,O,N) ∧ cond_order_sat_l(E,K,E) ∧
          refines_sat_l(H,J,C,P,I₀,T,r,q,N) ∧ refines_sat_l(H,J,L,W,D,V,p,l,E) ∧
          iso_sat_l(p,N,O,E,K,f)⟫
end

variable {A R B S z U F G X p : M.Domain}
theoremₛ identifies (left : BooleanZF.Cba_d pairs A R z) (right : BooleanZF.Cba_d pairs B S z)
    (src : Action_d pairs A R F U) (tgt : Action_d pairs B S G U)
    (common : ∀ u, M.mem u U → ∀ v, M.mem v U → (ent u v R ↔ ent u v S))
    (proj : ∀ a u, ent a u p → Ceiling_d M R U a u)
    (family : LocalFamily_d pairs A R B S z U X) :
    SupportsProjection_d pairs A R B S G U X p := by
  obtain_dep ⟨h,fn,law⟩ := family_law Z A R B S z G U X left right tgt family
  refine ⟨h,fn,?_⟩
  intro a u au e ae
  obtain_dep ⟨join,t,mixed⟩ := law a e ae
  have cut : Ceiling_d M R U a t := ⟨mixed.1,fun v hv =>
    (common t mixed.1 v hv).trans (mixed.2.2.2 v hv)⟩
  have eq := unique_ceiling Z left src (proj a u au) cut
  subst t
  exact ⟨join,mixed⟩

theoremₛ construct_amalgam : Amalgam_d pairs := by
  intro A R B S z U F G left right actA actB common
  obtain_dep ⟨D,V,I₀,T,g,srcB,base,od,oi,bg,readB,_⟩ :=
    build_projection Z B S z G U right actB
  have other : PositivePart_d M U R z I₀ T := by
    refine ⟨base.1,?_⟩
    intro x y
    refine (base.2 x y).trans ?_
    constructor
    · rintro ⟨hx,hy,e⟩
      exact ⟨hx,hy,(common x ((base.1 x).mp hx).1 y ((base.1 y).mp hy).1).mpr e⟩
    rintro ⟨hx,hy,e⟩
    exact ⟨hx,hy,(common x ((base.1 x).mp hx).1 y ((base.1 y).mp hy).1).mp e⟩
  obtain_dep ⟨C,P,srcA⟩ := positive_part Z A R z
  have oc := part_order Z left (fun _ h => h) srcA
  obtain_dep ⟨q,aq,readA⟩ := fixed_projection Z left actA srcA other
  obtain_dep ⟨L,W,mid⟩ := make_grid Z D V C P g q
  have ol := order Z mid od oc
  obtain_dep ⟨l,pr,fst⟩ := first Z bg aq mid
  refine ⟨C,P,D,V,I₀,T,q,g,L,W,l,srcA,srcB,base,oc,od,oi,aq,bg,?_,?_,mid,ol,
    refine_rectangle Z bg aq mid.1,pr,fst,?_⟩
  · exact fun _ => identifies Z left right actA actB common (fun a u e => ((readA a u).mp e).2)
  · exact fun _ => identifies Z right left actB actA (fun x hx y hy => (common x hx y hy).symm)
      (fun b u e => ((readB b u).mp e).2)
  intro H J p oh top
  obtain_dep ⟨r,proj,comp⟩ := compose Z top bg
  obtain_dep ⟨N,O,flat⟩ := make_grid Z H J C P r q
  obtain_dep ⟨E,K,nested⟩ := make_grid Z H J L W p l
  obtain_dep ⟨f,iso⟩ := rebracket Z top comp fst mid flat nested
  exact ⟨r,N,O,E,K,f,proj,comp,flat,nested,order Z flat oh oc,order Z nested oh ol,
    refine_rectangle Z proj aq flat.1,refine_rectangle Z top pr nested.1,iso⟩

def amalgam : Sentence := ⟨amalgam_m,amalgam_m_freeClosed⟩

theoremₛ derives_amalgam : Derives ZFC amalgam := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let I := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (amalgam_sat_l I z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr (construct_amalgam z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
