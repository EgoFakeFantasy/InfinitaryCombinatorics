import Formalizations.MeetingMADNegativeInner.NativeRandomFiniteRead

/-! The actual random generic destroys any MAD whose ideal reduces to
the fixed dyadic summable ideal. The new infinite set is the image of
the generic real's checked finite prefixes, and checked rows meeting
any old actor are genuinely bounded. -/
namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable {w P C R K W F A : M.Domain}

theoremₛ native_random_destroys_dyadic (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (grid : DyadicGrid_d pairs w K W) (mad : MadFamily_d pairs w A)
    (red : DyadicReduction_d pairs w K W A F)
    (pos : NativeRandomPoset_d pairs w P C R)
    {G : M.Domain → Prop} (gen : Generic_d M C R C G) :
    ∃ (e : M.Domain → (extension_l M zf C R C G).Domain),
      (∀ a y, (extension_l M zf C R C G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y) ∧
      (∀ a s, Check_d M P a s → Qval_d M C R C G s (e a)) ∧
      ¬MadFamily_d (pairing (preserves_zfc_l (native_random_order Z hw power pos).1 Z gen)) (e w) (e A) := by
  let O := (native_random_order Z hw power pos).1
  let N := extension_l M zf C R C G
  let nz := preserves_zfc_l O Z gen
  obtain_dep ⟨b,hb⟩ := gen.inhabited
  have top := native_random_order Z hw power pos
  have hP := gen.upward b P hb top.2.1 (top.2.2 b (gen.proper b hb).1)
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l O zf gen hP
  have nat := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l nz)) hw
  obtain_dep ⟨J,book⟩ := trace_decode_book Z hw grid
  obtain_dep ⟨x,_,prefread⟩ := native_random_real_in_extension Z hw pos O gen hP nz e chk inj full
  let w' := e w
  let J' := e J
  let W' := e W
  let F' := e F
  obtainₛ Y,law := ⟪z ∈ w' | ∃ i ∈ w', randomGridRead_sat_l(J',W',F',x,i,z)⟫
  have mem {a b} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj full
  have infinite : InfiniteReal_d N (e w) Y := by
    refine ⟨fun z hz => ((law z).mp hz).1,?_⟩
    intro n hn
    obtain ⟨n₀,nw,rfl⟩ := (full w n).mp hn
    obtain_dep ⟨s,succ,sw⟩ := hw.1.2 n₀ nw
    obtain_dep ⟨V,pre,small⟩ := red.2 s (native_finite_initial_ideal_small Z hw nw succ sw)
    obtain_dep ⟨a,aw,avoid⟩ := random_grid_read_avoids Z nz hw power grid book pos gen e inj full prefread pre small
    obtain_dep ⟨z,zw,rz⟩ := random_grid_read_exists Z nz hw power grid book pos gen e inj full prefread red.1 aw
    have outside := avoid a aw (KP.mem_irrefl_d kp a) z rz
    have zY := (law z).mpr ⟨zw,e a,mem.mpr aw,rz⟩
    obtain ⟨v,vw,rfl⟩ := (full w z).mp zw
    have nlt : M.mem n₀ v := by
      rcases (hw.isOrdinal kp).compare_eq_l Z.1 nw vw with eq | lt | gt
      · exact (outside (mem.mpr ((succ v).mpr (.inr (eq ▸ fun _ => Iff.rfl))))).elim
      · exact lt
      · exact (outside (mem.mpr ((succ v).mpr (.inl gt)))).elim
    exact ⟨e v,zY,mem.mpr nlt⟩
  have disjoint : ∀ u, N.mem u (e A) → ¬MeetsInf_d N (e w) Y u := by
    intro u uA
    obtain ⟨U,UA,rfl⟩ := (full A u).mp uA
    obtain_dep ⟨V,pre,small⟩ := red.2 U (native_actor_ideal_small Z hw mad UA)
    obtain_dep ⟨a,aw,avoid⟩ := random_grid_read_avoids Z nz hw power grid book pos gen e inj full prefread pre small
    obtain_dep ⟨r,rw,bound⟩ := native_grid_initial_values_bound Z hw grid red.1 aw
    intro H
    obtain_dep ⟨z,zY,zU,rz⟩ := H (e r) (mem.mpr rw)
    obtain_dep ⟨_,i,iw,read⟩ := (law z).mp zY
    obtain ⟨i₀,iw₀,rfl⟩ := (full w i).mp iw
    have ia : M.mem i₀ a := Classical.byContradiction (fun no => avoid i₀ iw₀ no z read zU)
    obtain_dep ⟨q,t,g,b,p,v,qG,ti,dec,ig,tb,pair,pW,pv,ev⟩ :=
      random_grid_read_pull Z nz hw power grid pos gen e inj full prefread iw₀ read
    have vr := bound i₀ b p v ia pair pW pv
    have rv := mem.mp (ev.symm ▸ rz)
    exact KP.mem_irrefl_d kp r (((hw.isOrdinal kp).mem rw).transitive v vr r rv)
  refine ⟨e,full,chk,?_⟩
  intro h
  obtain_dep ⟨u,hu,inf⟩ := h.2.2.2 Y infinite
  exact disjoint u hu inf

#print axioms native_random_destroys_dyadic
end Formalizations.MeetingMADNegativeInner