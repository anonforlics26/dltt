{-# OPTIONS --safe #-}
module Functions where

open import Base

private
  variable
    ℓ ℓ' : Level

module _ {Δ : sply ℓ} {A : ltyp ℓ} {B : A ⇒ ltyp} {m : ℕ} {b : {x : A ．} → B x ．} where
  ⊸I : ({x : A ．} → Δ ⨾ (x ∶ A) ^ m ⊩ b ∶ B x)
    → Δ ⊩ (λ x → b) ∶ ⟨ x ∈ A ⟩^ m ⊸ B x
  ⊸I δ = bind (λ x → curry δ)


module _ {A : ltyp ℓ} {B : A ⇒ ltyp} {Δ₀ Δ₁ : sply ℓ} {m : ℕ} {f : (x : A ．) → B x ．} {a : A ．} where
  ⊸App : -- _﹫_
    Δ₀ ⊩ f ∶ ⟨ x ∈ A ⟩^ m ⊸ B x
    → (Δ₁ ⊩ a ∶ A)
    → (Δ₀ ⨾ Δ₁ ^ m ⊩ f a ∶ B a)
  ⊸App δ₀ δ₁ = uncurry (free δ₀ a) ∘ id Δ₀ ⨾ᶠ ⊩^ m δ₁

module _ {A : ltyp ℓ} {B : A ⇒ ltyp} {Δ₀ Δ₁ : sply ℓ} {m : ℕ} {b : {x : A ．} → B x ．} {a : A ．} where
  ⊸β : ({x : A ．} → Δ₀ ⨾ (x ∶ A) ^ m ⊩ b ∶ B x)
      → (Δ₁ ⊩ a ∶ A)
    → (Δ₀ ⨾ Δ₁ ^ m ⊩ (λ x → b {a}) a ∶ B a)
  ⊸β δ₀ δ₁ = δ₀ {a} ∘ id Δ₀ ⨾ᶠ ⊩^ m δ₁


open import Pair

module _ {A B : ltyp ℓ} {(a , b) : (A ⊗ B) ．} where
  snd⊸ : ◇ ⊩ snd ∶ (⟨ A ⟩^ 0 ⊗ B) ⊸ B
  snd⊸ = ⊸I {A = ⟨ A ⟩^ 0 ⊗ B} {λ _ → B} {1} (unitl _ ∘ id _ ⨾ᶠ (unitl _ ∘ unitr _))



